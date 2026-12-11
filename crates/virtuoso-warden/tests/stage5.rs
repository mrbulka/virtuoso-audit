mod common;

use std::io::{BufRead, BufReader};
use std::process::{Command, Stdio};
use std::time::Duration;
use virtuoso_admission::keys::generate_ed25519_keypair;
use virtuoso_transport::envelope::seal_envelope;

use common::s3::{e2e_exchange, e2e_handshake, encode_close, encode_open_voucher, encode_req, encode_sealed_deploy, make_voucher, now_sec};
use common::{
    assert_no_executors, exec_bin, free_port, hello_wasm_path, spawn_warden_with_args,
    stateful_wasm_path, warden_bin, ws_connect,
};

fn run_cli(args: &[&str]) -> String {
    let out = Command::new(warden_bin()).args(args).output().expect("run warden cli");
    assert!(
        out.status.success(),
        "cli {:?} failed:\nstdout: {}\nstderr: {}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("utf8 stdout")
}

fn parse_field(stdout: &str, key: &str) -> String {
    stdout
        .lines()
        .find_map(|l| l.strip_prefix(key))
        .expect("missing cli field")
        .trim()
        .to_string()
}

#[tokio::test]
async fn test15_cli_attest_deploy_and_session_e2e() {
    let kg_p = run_cli(&["keygen"]);
    let p_pk = parse_field(&kg_p, "pubkey:");
    let p_sk = parse_field(&kg_p, "pkcs8:");

    let kg_v = run_cli(&["keygen"]);
    let v_pk = parse_field(&kg_v, "pubkey:");
    let v_sk = parse_field(&kg_v, "pkcs8:");

    let p_arg = format!("1:{}", p_pk);
    let port = free_port().await;
    let _w = spawn_warden_with_args(port, true, &[
        "--require-e2e", "--validate-on-deploy", "--scrub-logs",
        "--provider-key", &p_arg, "--voucher-issuer-key", &v_pk,
        "--open-base-ms", "10", "--turn-base-ms", "20",
    ]);
    let url = format!("wss://127.0.0.1:{}", port);

    let attest_out = run_cli(&["attest", "--url", &url, "--dev-mock"]);
    assert_eq!(parse_field(&attest_out, "status:"), "DevMock");
    assert_eq!(parse_field(&attest_out, "warden_pub:").len(), 64);

    let wasm_path = hello_wasm_path();
    let dep_out = run_cli(&[
        "deploy-sealed", "--url", &url, "--dev-mock",
        "--provider-id", "1", "--provider-key-hex", &p_sk,
        "--wasm", wasm_path.to_str().unwrap(),
    ]);
    let dig = parse_field(&dep_out, "deployed_digest:");
    assert_eq!(dig.len(), 64);

    let v_out = run_cli(&[
        "mint-voucher", "--issuer-key-hex", &v_sk,
        "--infer-tokens", "0", "--max-session-secs", "120",
        "--allowed-digest-hex", &dig,
    ]);
    let voucher_hex = parse_field(&v_out, "voucher:");

    let reply = run_cli(&[
        "run-session", "--url", &url, "--dev-mock",
        "--provider-id", "1", "--digest", &dig, "--voucher", &voucher_hex,
        "--infer-tokens", "0", "--input", "cli stage5 check",
    ]);
    assert!(reply.contains("cli stage5 check"), "unexpected cli reply: {}", reply);

    tokio::time::sleep(Duration::from_millis(200)).await;
    assert_no_executors();
}

#[tokio::test]
async fn test16_scrubbed_logs_zero_canary_leak() {
    let (p_sk, p_pk) = generate_ed25519_keypair();
    let (v_sk, v_pk) = generate_ed25519_keypair();
    let p_arg = format!("1:{}", hex::encode(p_pk));
    let v_arg = hex::encode(v_pk);
    let port = free_port().await;

    let mut cmd = Command::new(warden_bin());
    cmd.args([
        "serve", "--listen", &format!("127.0.0.1:{}", port),
        "--executor", exec_bin().to_str().unwrap(),
        "--dev-no-tdx", "--require-e2e", "--scrub-logs",
        "--provider-key", &p_arg, "--voucher-issuer-key", &v_arg,
        "--open-base-ms", "10", "--turn-base-ms", "20",
    ]);
    if let Ok(v) = std::env::var("VIRTUOSO_MINIJAIL") { cmd.args(["--minijail", &v]); }
    if let Ok(v) = std::env::var("VIRTUOSO_EMPTY_ROOT") { cmd.args(["--empty-root", &v]); }
    if let Ok(v) = std::env::var("VIRTUOSO_EXEC_USER") { cmd.args(["--exec-user", &v]); }
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn scrubbed warden");
    let stderr = child.stderr.take().unwrap();
    let (rtx, rrx) = std::sync::mpsc::channel();
    let log_reader = std::thread::spawn(move || {
        let mut captured = String::new();
        let mut notified = false;
        for line in BufReader::new(stderr).lines().map_while(Result::ok) {
            if !notified && line.contains("Listening on wss://") {
                let _ = rtx.send(());
                notified = true;
            }
            captured.push_str(&line);
            captured.push('\n');
        }
        captured
    });
    rrx.recv_timeout(Duration::from_secs(5)).expect("warden listening");

    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(stateful_wasm_path()).expect("read stateful_wasm.wasm");
    let canary = "TOP_SECRET_CANARY_999111";

    let (mut ws, _) = ws_connect(&url).await;
    let (mut chan, _, _, _) = e2e_handshake(&mut ws, true).await;
    let env = seal_envelope(&[0x55u8; 32], [5u8; 12], 128, 100_000_000, &wasm);
    let (dep, dig) = encode_sealed_deploy(1, &p_sk, [0x55u8; 32], [5u8; 16], &env);
    let _ = e2e_exchange(&mut ws, &mut chan, dep).await;

    let sv = make_voucher(&v_sk, 0, 120, now_sec() + 600, dig, 77);
    let (_, ob) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig, 1_000_000, 64, 0, &sv)).await;
    let sid = u64::from_le_bytes(ob[..8].try_into().unwrap());
    let _ = e2e_exchange(&mut ws, &mut chan, encode_req(sid, canary.as_bytes())).await;
    let _ = e2e_exchange(&mut ws, &mut chan, encode_req(sid, &[0xFE])).await;
    let _ = e2e_exchange(&mut ws, &mut chan, encode_close(sid)).await;
    ws.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(150)).await;

    unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM); }
    let _ = child.wait();
    let stderr_all = log_reader.join().unwrap();
    assert!(!stderr_all.contains(canary), "secret canary leaked to stderr: {}", stderr_all);
    assert_no_executors();
}
