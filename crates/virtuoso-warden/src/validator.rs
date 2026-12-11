use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use virtuoso_proto as proto;

use crate::sandbox::Executor;
use crate::server::Config;

const VALIDATE_DEADLINE: Duration = Duration::from_secs(10);

pub async fn validate_wasm_oneshot(wasm: &[u8], cfg: &Config) -> Result<(), &'static str> {
    let mut exec = Executor::spawn(
        &cfg.minijail,
        &cfg.executor,
        &cfg.empty_root,
        &cfg.exec_user,
        cfg.dev_no_tdx,
    ).await.map_err(|_| "validator spawn failed")?;

    let ok = {
        let (w, r) = exec.pipes();
        let mut buf = Vec::with_capacity(5 + wasm.len());
        let res = proto::write_frame(&mut buf, proto::TAG_LOAD_WASM, wasm).is_ok()
            && tokio::time::timeout(VALIDATE_DEADLINE, async {
                w.write_all(&buf).await?;
                w.flush().await?;
                let mut hdr = [0u8; 4];
                r.read_exact(&mut hdr).await?;
                let total = u32::from_le_bytes(hdr) as usize;
                if total == 0 || total > proto::MAX_FRAME {
                    return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "frame"));
                }
                let mut f = vec![0u8; total];
                r.read_exact(&mut f).await?;
                Ok::<u8, std::io::Error>(f[0])
            }).await.ok().and_then(Result::ok) == Some(proto::TAG_READY);
        res
    };

    exec.kill().await;
    if ok { Ok(()) } else { Err("worker validation failed") }
}
