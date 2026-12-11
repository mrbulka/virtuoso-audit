mod common;

use std::os::unix::io::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use ring::digest::{digest, SHA256};
use virtuoso_proto as proto;

use common::{
    assert_no_executors, escape_probe_bin, free_port, hello_wasm_path, insecure_connector,
    spawn_warden, wasm_infinite_loop, wasm_with_import, wasm_with_start, ws_connect, ws_exchange,
};

#[tokio::test]
async fn test1_e2e_hello_world() {
    let port = free_port().await;
    let mut warden = spawn_warden(port, true);
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(hello_wasm_path()).expect("read hello_wasm.wasm");

    let (mut ws, cert_der) = ws_connect(&url).await;
    let (tag, quote) = ws_exchange(&mut ws, vec![proto::MSG_GET_QUOTE]).await;
    assert_eq!(tag, proto::MSG_QUOTE_RESP);
    assert_eq!(quote.len(), 64);
    assert_eq!(&quote[..32], digest(&SHA256, &cert_der).as_ref());

    let mut load = vec![proto::MSG_LOAD_WORKER];
    load.extend_from_slice(&wasm);
    let (tag, body) = ws_exchange(&mut ws, load).await;
    assert_eq!(tag, proto::MSG_WORKER_READY, "load failed: {}", String::from_utf8_lossy(&body));

    for (inp, exp) in [(&b"world"[..], &b"hello world"[..]), (b"", b"hello world"), (b"virtuoso", b"hello virtuoso")] {
        let mut req = vec![proto::MSG_REQUEST];
        req.extend_from_slice(inp);
        let (tag, reply) = ws_exchange(&mut ws, req).await;
        assert_eq!(tag, proto::MSG_REPLY, "request failed: {}", String::from_utf8_lossy(&reply));
        assert_eq!(reply, exp);
    }

    let second = tokio::time::timeout(
        Duration::from_secs(3),
        tokio_tungstenite::connect_async_tls_with_config(
            &url, None, false, Some(insecure_connector(Arc::new(Mutex::new(None)))),
        ),
    ).await;
    assert!(matches!(second, Ok(Err(_))), "concurrent second session must be rejected");

    ws.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(300)).await;
    assert!(warden.0.try_wait().unwrap().is_none(), "warden exited unexpectedly");
    assert_no_executors();
}

#[tokio::test]
async fn test2_untrusted_wasm_rejection() {
    let port = free_port().await;
    let _warden = spawn_warden(port, true);
    let url = format!("wss://127.0.0.1:{}", port);

    for (label, bad_wasm) in [("import", wasm_with_import()), ("start", wasm_with_start())] {
        let (mut ws, _) = ws_connect(&url).await;
        let mut load = vec![proto::MSG_LOAD_WORKER];
        load.extend_from_slice(&bad_wasm);
        let (tag, body) = ws_exchange(&mut ws, load).await;
        assert_eq!(tag, proto::MSG_ERROR, "wasm with {} must be rejected", label);
        assert_eq!(
            String::from_utf8_lossy(&body),
            "worker init fault",
            "wasm with {} failed for wrong reason",
            label
        );
        ws.close(None).await.ok();
        tokio::time::sleep(Duration::from_millis(200)).await;
        assert_no_executors();
    }

    let (mut ws, _) = ws_connect(&url).await;
    let mut load = vec![proto::MSG_LOAD_WORKER];
    load.extend_from_slice(&wasm_infinite_loop());
    let (tag, body) = ws_exchange(&mut ws, load).await;
    assert_eq!(tag, proto::MSG_WORKER_READY, "loop wasm failed to load: {}", String::from_utf8_lossy(&body));

    let (tag, body) = ws_exchange(&mut ws, vec![proto::MSG_REQUEST, b'x']).await;
    assert_eq!(tag, proto::MSG_ERROR, "infinite loop must trap on fuel exhaustion");
    assert_eq!(String::from_utf8_lossy(&body), "worker fault", "infinite loop failed for wrong reason");
    ws.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(300)).await;
    assert_no_executors();
}

#[test]
fn test3_adversarial_escape_probe() {
    let probe = escape_probe_bin();
    let use_jail = unsafe { libc::geteuid() == 0 } && Path::new("/usr/local/bin/minijail0").exists();

    for (op, expected_sig, jail_code) in [
        (1u8, libc::SIGSYS, 253),
        (2u8, libc::SIGSYS, 253),
        (3u8, libc::SIGSYS, 253),
        (4u8, libc::SIGSYS, 253),
        (5u8, libc::SIGSEGV, 139),
        (6u8, libc::SIGSYS, 253),
    ] {
        let mut fds = [0i32; 2];
        assert_eq!(unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) }, 0);
        let r_owned = unsafe { OwnedFd::from_raw_fd(fds[0]) };
        let r_fd = r_owned.as_raw_fd();

        let mut cmd = if use_jail {
            let bind = format!("{},/exec,0", probe.display());
            let mut c = Command::new("/usr/local/bin/minijail0");
            c.args(["-u", "virtuoso-exec", "-g", "virtuoso-exec", "-c", "0", "--ambient", "-n", "--uts", "-v", "-P", "/opt/virtuoso/empty", "-b", &bind, "-e", "-l", "--", "/exec"]);
            c
        } else {
            Command::new(&probe)
        };
        cmd.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
        unsafe {
            cmd.pre_exec(move || {
                if r_fd != 3 {
                    if libc::dup2(r_fd, 3) < 0 { libc::_exit(1); }
                } else if libc::fcntl(3, libc::F_SETFD, 0) < 0 {
                    libc::_exit(1);
                }
                Ok(())
            });
        }
        let mut child = cmd.spawn().expect("spawn escape probe");
        drop(r_owned);
        unsafe {
            libc::write(fds[1], &op as *const u8 as *const libc::c_void, 1);
            libc::close(fds[1]);
        }
        let status = child.wait().expect("wait probe");
        if use_jail {
            assert_eq!(status.code(), Some(jail_code), "op {} expected minijail exit {}, got {:?}", op, jail_code, status);
        } else {
            assert_eq!(status.signal(), Some(expected_sig), "op {} expected signal {}, got {:?}", op, expected_sig, status);
        }
    }
}

#[tokio::test]
#[ignore]
async fn test4_live_tdx_smoke() {
    let port = free_port().await;
    let _warden = spawn_warden(port, false);
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(hello_wasm_path()).expect("read hello_wasm.wasm");

    let (mut ws, cert_der) = ws_connect(&url).await;
    let cert_hash = digest(&SHA256, &cert_der);
    let (tag, quote) = ws_exchange(&mut ws, vec![proto::MSG_GET_QUOTE]).await;
    assert_eq!(tag, proto::MSG_QUOTE_RESP);
    assert!(quote.len() > 1000, "expected full TDX quote, got {} bytes", quote.len());
    assert!(quote.windows(32).any(|w| w == cert_hash.as_ref()), "TDX quote missing bound cert digest");

    let mut load = vec![proto::MSG_LOAD_WORKER];
    load.extend_from_slice(&wasm);
    let (tag, body) = ws_exchange(&mut ws, load).await;
    assert_eq!(tag, proto::MSG_WORKER_READY, "load failed: {}", String::from_utf8_lossy(&body));

    let mut req = vec![proto::MSG_REQUEST];
    req.extend_from_slice(b"world");
    let (tag, reply) = ws_exchange(&mut ws, req).await;
    assert_eq!(tag, proto::MSG_REPLY);
    assert_eq!(reply, b"hello world");

    ws.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(400)).await;
    assert_no_executors();
}
