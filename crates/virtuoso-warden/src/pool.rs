use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use tokio::sync::Mutex;

use crate::sandbox::Executor;
use crate::scheduler::{pin_pid_to_cpu, worker_cpu_for_core};
use crate::server::Config;

pub struct ExecutorPool {
    idle: Mutex<Vec<Executor>>,
    closed: AtomicBool,
    target_size: usize,
    cfg: Arc<Config>,
}

impl ExecutorPool {
    pub fn new(target_size: usize, cfg: Arc<Config>) -> Arc<Self> {
        let pool = Arc::new(Self {
            idle: Mutex::new(Vec::with_capacity(target_size)),
            closed: AtomicBool::new(false),
            target_size,
            cfg,
        });
        if target_size > 0 {
            let p = pool.clone();
            tokio::spawn(async move { p.refill().await; });
        }
        pool
    }

    pub async fn claim(self: &Arc<Self>, assigned_core: u32) -> std::io::Result<Executor> {
        let exec = match self.idle.lock().await.pop() {
            Some(e) => {
                if !self.closed.load(Ordering::Acquire) {
                    let p = self.clone();
                    tokio::spawn(async move { p.refill().await; });
                }
                e
            }
            None => self.spawn_blank().await?,
        };
        if let Some(pid) = exec.pid() {
            let _ = pin_pid_to_cpu(pid, worker_cpu_for_core(assigned_core));
        }
        Ok(exec)
    }

    pub async fn shutdown(&self) {
        self.closed.store(true, Ordering::Release);
        let mut drained = Vec::new();
        {
            let mut guard = self.idle.lock().await;
            std::mem::swap(&mut *guard, &mut drained);
        }
        for mut exec in drained {
            exec.kill().await;
        }
    }

    async fn refill(&self) {
        loop {
            if self.closed.load(Ordering::Acquire) || self.idle.lock().await.len() >= self.target_size {
                return;
            }
            match self.spawn_blank().await {
                Ok(mut exec) => {
                    if self.closed.load(Ordering::Acquire) {
                        exec.kill().await;
                        return;
                    }
                    let mut guard = self.idle.lock().await;
                    if !self.closed.load(Ordering::Acquire) && guard.len() < self.target_size {
                        guard.push(exec);
                    } else {
                        drop(guard);
                        exec.kill().await;
                        return;
                    }
                }
                Err(_) => return,
            }
        }
    }

    async fn spawn_blank(&self) -> std::io::Result<Executor> {
        Executor::spawn(
            &self.cfg.minijail,
            &self.cfg.executor,
            &self.cfg.empty_root,
            &self.cfg.exec_user,
            self.cfg.dev_no_tdx,
        ).await
    }
}
