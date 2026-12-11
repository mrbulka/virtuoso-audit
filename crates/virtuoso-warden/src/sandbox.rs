use std::os::unix::io::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::unix::pipe::{Receiver, Sender};
use tokio::process::Child;
use virtuoso_proto as proto;

const STEP_FUEL: u64 = 100_000_000;
const DEADLINE: Duration = Duration::from_secs(30);
const CGROUP_MEM_MAX: &str = "134217728";
const CGROUP_PIDS_MAX: &str = "16";

static SESSION_SEQ: AtomicU64 = AtomicU64::new(1);

pub struct Executor {
    child: Child,
    write_pipe: Sender,
    read_pipe: Receiver,
    cgroup_dir: Option<PathBuf>,
}

impl Executor {
    pub async fn spawn(
        minijail: &str,
        executor_bin: &str,
        empty_root: &str,
        exec_user: &str,
        dev_no_tdx: bool,
    ) -> std::io::Result<Self> {
        let use_jail = std::path::Path::new(minijail).exists();
        if !use_jail && !dev_no_tdx {
            return Err(std::io::Error::new(std::io::ErrorKind::NotFound, "minijail0 not found"));
        }

        let (pipe_r_raw, pipe_w_raw) = make_pipe()?;
        let (pipe_r2_raw, pipe_w2_raw) = make_pipe()?;

        let cgroup = if dev_no_tdx {
            create_session_cgroup().ok()
        } else {
            Some(create_session_cgroup()?)
        };
        let cg_procs = match &cgroup {
            Some(dir) => Some(std::fs::OpenOptions::new().write(true).open(dir.join("cgroup.procs"))?),
            None => None,
        };
        let cg_fd: i32 = cg_procs.as_ref().map(|f| f.as_raw_fd()).unwrap_or(-1);
        let mut cmd = if use_jail {
            let bind_exec = format!("{},/exec,0", executor_bin);
            let mut c = tokio::process::Command::new(minijail);
            c.args([
                "-u", exec_user,
                "-g", exec_user,
                "-c", "0",
                "--ambient",
                "-n",
                "--uts",
                "-v",
                "-P", empty_root,
                "-b", &bind_exec,
                "-e",
                "-l",
                "--",
                "/exec",
            ]);
            c
        } else {
            tokio::process::Command::new(executor_bin)
        };

        cmd.env_clear();
        cmd.stdin(std::process::Stdio::null());
        cmd.stdout(std::process::Stdio::null());
        cmd.stderr(std::process::Stdio::null());

        let pipe_r_fd = pipe_r_raw.as_raw_fd();
        let pipe_w2_fd = pipe_w2_raw.as_raw_fd();

        unsafe {
            cmd.pre_exec(move || {
                if cg_fd >= 0 {
                    let zero = b"0\n";
                    if libc::write(cg_fd, zero.as_ptr() as *const libc::c_void, zero.len()) < 0 {
                        libc::_exit(1);
                    }
                }
                place_fds(pipe_r_fd, pipe_w2_fd);
                Ok(())
            });
        }

        let child = match cmd.spawn() {
            Ok(c) => c,
            Err(e) => {
                drop(cg_procs);
                if let Some(ref dir) = cgroup { let _ = std::fs::remove_dir(dir); }
                return Err(e);
            }
        };

        drop(cg_procs);
        drop(pipe_r_raw);
        drop(pipe_w2_raw);

        let write_pipe = Sender::from_owned_fd(pipe_w_raw)?;
        let read_pipe = Receiver::from_owned_fd(pipe_r2_raw)?;

        Ok(Executor {
            child,
            write_pipe,
            read_pipe,
            cgroup_dir: cgroup,
        })
    }

    pub fn pid(&self) -> Option<u32> {
        self.child.id()
    }

    pub fn pipes(&mut self) -> (&mut Sender, &mut Receiver) {
        (&mut self.write_pipe, &mut self.read_pipe)
    }

    pub async fn load_wasm(&mut self, wasm: &[u8]) -> std::io::Result<()> {
        let mut buf = Vec::with_capacity(5 + wasm.len());
        proto::write_frame(&mut buf, proto::TAG_LOAD_WASM, wasm)?;
        tokio::time::timeout(DEADLINE, async {
            self.write_pipe.write_all(&buf).await?;
            self.write_pipe.flush().await
        })
        .await
        .map_err(|_| std::io::Error::new(std::io::ErrorKind::TimedOut, "load write timeout"))??;

        let (tag, _) = tokio::time::timeout(DEADLINE, read_frame_async(&mut self.read_pipe))
            .await
            .map_err(|_| std::io::Error::new(std::io::ErrorKind::TimedOut, "init timeout"))??;

        if tag != proto::TAG_READY {
            return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "worker init fault"));
        }
        Ok(())
    }

    pub async fn step(&mut self, event_bytes: &[u8]) -> std::io::Result<Vec<u8>> {
        let step_payload = proto::encode_step(STEP_FUEL, event_bytes);
        let mut buf = Vec::with_capacity(5 + step_payload.len());
        proto::write_frame(&mut buf, proto::TAG_STEP, &step_payload)?;
        tokio::time::timeout(DEADLINE, async {
            self.write_pipe.write_all(&buf).await?;
            self.write_pipe.flush().await
        })
        .await
        .map_err(|_| std::io::Error::new(std::io::ErrorKind::TimedOut, "step write timeout"))??;

        let (tag, payload) = tokio::time::timeout(DEADLINE, read_frame_async(&mut self.read_pipe))
            .await
            .map_err(|_| std::io::Error::new(std::io::ErrorKind::TimedOut, "step timeout"))??;

        match tag {
            proto::TAG_REPLY => Ok(payload),
            proto::TAG_FAULT => Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "worker fault")),
            _ => Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "unexpected tag")),
        }
    }

    pub async fn kill(&mut self) {
        if let Some(dir) = &self.cgroup_dir {
            let _ = std::fs::write(dir.join("cgroup.kill"), b"1\n");
        }
        let _ = self.child.kill().await;
        let _ = self.child.wait().await;
        if let Some(dir) = self.cgroup_dir.take() {
            for _ in 0..20 {
                if std::fs::remove_dir(&dir).is_ok() {
                    break;
                }
                tokio::time::sleep(Duration::from_millis(20)).await;
            }
        }
    }
}

impl Drop for Executor {
    fn drop(&mut self) {
        if let Some(dir) = &self.cgroup_dir {
            let _ = std::fs::write(dir.join("cgroup.kill"), b"1\n");
        }
        let _ = self.child.start_kill();
        if let Some(dir) = self.cgroup_dir.take() {
            for _ in 0..5 {
                if std::fs::remove_dir(&dir).is_ok() {
                    break;
                }
                std::thread::sleep(Duration::from_millis(10));
            }
        }
    }
}

fn create_session_cgroup() -> std::io::Result<PathBuf> {
    let seq = SESSION_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = PathBuf::from(format!("/sys/fs/cgroup/virtuoso-{}-{}", std::process::id(), seq));
    std::fs::create_dir(&dir)?;
    if let Err(e) = std::fs::write(dir.join("memory.max"), CGROUP_MEM_MAX)
        .and_then(|_| std::fs::write(dir.join("pids.max"), CGROUP_PIDS_MAX))
    {
        let _ = std::fs::remove_dir(&dir);
        return Err(e);
    }
    Ok(dir)
}

async fn read_frame_async(r: &mut Receiver) -> std::io::Result<(u8, Vec<u8>)> {
    let mut hdr = [0u8; 4];
    r.read_exact(&mut hdr).await?;
    let total = u32::from_le_bytes(hdr) as usize;
    if total == 0 || total > proto::MAX_FRAME {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "frame size"));
    }
    let mut buf = vec![0u8; total];
    r.read_exact(&mut buf).await?;
    Ok((buf[0], buf[1..].to_vec()))
}

fn make_pipe() -> std::io::Result<(OwnedFd, OwnedFd)> {
    let mut fds = [0i32; 2];
    if unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) })
}

unsafe fn place_fds(r_fd: RawFd, mut w_fd: RawFd) {
    if w_fd == 3 {
        let tmp = libc::fcntl(w_fd, libc::F_DUPFD_CLOEXEC, 5);
        if tmp < 0 {
            libc::_exit(1);
        }
        w_fd = tmp;
    }
    if r_fd == 3 {
        if libc::fcntl(3, libc::F_SETFD, 0) < 0 {
            libc::_exit(1);
        }
    } else if libc::dup2(r_fd, 3) < 0 {
        libc::_exit(1);
    }
    if w_fd == 4 {
        if libc::fcntl(4, libc::F_SETFD, 0) < 0 {
            libc::_exit(1);
        }
    } else if libc::dup2(w_fd, 4) < 0 {
        libc::_exit(1);
    }
}
