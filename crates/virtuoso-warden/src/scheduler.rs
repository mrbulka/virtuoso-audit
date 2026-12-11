use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use tokio::sync::{mpsc, oneshot};

pub struct CorePermit {
    done: Option<oneshot::Sender<()>>,
}

impl Drop for CorePermit {
    fn drop(&mut self) {
        if let Some(tx) = self.done.take() {
            let _ = tx.send(());
        }
    }
}

struct QueuedJob {
    deadline_ms: u64,
    seq: u64,
    grant: oneshot::Sender<CorePermit>,
}

impl PartialEq for QueuedJob {
    fn eq(&self, other: &Self) -> bool {
        self.deadline_ms == other.deadline_ms && self.seq == other.seq
    }
}
impl Eq for QueuedJob {}
impl PartialOrd for QueuedJob {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for QueuedJob {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.deadline_ms.cmp(&other.deadline_ms).then_with(|| self.seq.cmp(&other.seq))
    }
}

pub struct CoreScheduler {
    queues: Vec<mpsc::UnboundedSender<QueuedJob>>,
    seq: AtomicU64,
    deadline_misses: AtomicU64,
}

impl CoreScheduler {
    pub fn new(num_cores: u32) -> Arc<Self> {
        let count = num_cores.max(1) as usize;
        let mut queues = Vec::with_capacity(count);
        for _ in 0..count {
            let (tx, rx) = mpsc::unbounded_channel();
            tokio::spawn(core_dispatch_loop(rx));
            queues.push(tx);
        }
        Arc::new(Self {
            queues,
            seq: AtomicU64::new(1),
            deadline_misses: AtomicU64::new(0),
        })
    }

    pub async fn acquire(&self, core: u32, deadline_ms: u64) -> Option<CorePermit> {
        let idx = (core as usize) % self.queues.len();
        let (tx, rx) = oneshot::channel();
        let seq = self.seq.fetch_add(1, Ordering::Relaxed);
        self.queues[idx].send(QueuedJob { deadline_ms, seq, grant: tx }).ok()?;
        rx.await.ok()
    }

    pub fn record_miss(&self) -> u64 {
        self.deadline_misses.fetch_add(1, Ordering::Relaxed) + 1
    }
}

async fn core_dispatch_loop(mut rx: mpsc::UnboundedReceiver<QueuedJob>) {
    let mut heap: BinaryHeap<Reverse<QueuedJob>> = BinaryHeap::new();
    let mut running: Option<oneshot::Receiver<()>> = None;

    loop {
        if running.is_none() {
            while let Ok(job) = rx.try_recv() {
                heap.push(Reverse(job));
            }
            while let Some(Reverse(job)) = heap.pop() {
                let (done_tx, done_rx) = oneshot::channel();
                if job.grant.send(CorePermit { done: Some(done_tx) }).is_ok() {
                    running = Some(done_rx);
                    break;
                }
            }
        }

        if let Some(done_rx) = running.take() {
            tokio::pin!(done_rx);
            loop {
                tokio::select! {
                    biased;
                    _ = &mut done_rx => break,
                    maybe = rx.recv() => match maybe {
                        Some(job) => heap.push(Reverse(job)),
                        None => return,
                    }
                }
            }
        } else {
            match rx.recv().await {
                Some(job) => heap.push(Reverse(job)),
                None => return,
            }
        }
    }
}

pub fn compute_deadline_ms(
    t_seg: u64,
    turn_base_ms: u64,
    f_seg: u64,
    quantum_fuel: u64,
    ipc_overhead: u64,
    rate: u64,
) -> u64 {
    let rate = rate.max(1);
    let total = f_seg.saturating_add(quantum_fuel).saturating_add(ipc_overhead);
    let slice_ms = total.div_ceil(rate);
    t_seg.saturating_add(turn_base_ms).saturating_add(slice_ms)
}

pub fn bucket_release_ms(target_ms: u64, now_ms: u64, base_ms: u64, min_quantum_ms: u64) -> (u64, u64, bool) {
    if now_ms <= target_ms {
        return (target_ms, min_quantum_ms, false);
    }
    let mut q = base_ms.max(min_quantum_ms).max(20);
    while target_ms.saturating_add(q) < now_ms {
        let next = q.saturating_mul(2);
        if next == q {
            break;
        }
        q = next;
    }
    (target_ms.saturating_add(q), q, true)
}

pub fn quantize_unix_sec(now_unix_sec: u64, quantum_secs: u64) -> u64 {
    let q = quantum_secs.max(1);
    (now_unix_sec / q) * q
}

pub fn worker_cpu_for_core(logical_core: u32) -> usize {
    let nproc = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    if nproc <= 1 {
        0
    } else {
        1 + ((logical_core as usize) % (nproc - 1))
    }
}

pub fn pin_pid_to_cpu(pid: u32, cpu: usize) -> std::io::Result<()> {
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_ZERO(&mut set);
        if cpu < libc::CPU_SETSIZE as usize {
            libc::CPU_SET(cpu, &mut set);
        }
        if libc::sched_setaffinity(pid as libc::pid_t, std::mem::size_of::<libc::cpu_set_t>(), &set) != 0 {
            return Err(std::io::Error::last_os_error());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn edf_orders_earliest_deadline_first() {
        let sched = CoreScheduler::new(1);
        let holder = sched.acquire(0, 10).await.unwrap();
        let s1 = sched.clone();
        let s2 = sched.clone();
        let order = Arc::new(std::sync::Mutex::new(Vec::new()));
        let o1 = order.clone();
        let o2 = order.clone();

        let t_late = tokio::spawn(async move {
            let _p = s1.acquire(0, 500).await.unwrap();
            o1.lock().unwrap().push(500u64);
        });
        let t_early = tokio::spawn(async move {
            let _p = s2.acquire(0, 50).await.unwrap();
            o2.lock().unwrap().push(50u64);
        });
        tokio::time::sleep(std::time::Duration::from_millis(30)).await;
        drop(holder);
        t_late.await.unwrap();
        t_early.await.unwrap();
        assert_eq!(*order.lock().unwrap(), vec![50, 500]);
    }

    #[test]
    fn overrun_bucketing_doubles_and_preserves_monotonic_quantum() {
        assert_eq!(bucket_release_ms(100, 90, 20, 0), (100, 0, false));
        assert_eq!(bucket_release_ms(100, 105, 20, 0), (120, 20, true));
        assert_eq!(bucket_release_ms(100, 125, 20, 0), (140, 40, true));
        assert_eq!(bucket_release_ms(100, 145, 20, 0), (180, 80, true));
        assert_eq!(bucket_release_ms(200, 205, 20, 80), (280, 80, true));
    }

    #[test]
    fn coarse_time_quantization_floors_to_quantum() {
        assert_eq!(quantize_unix_sec(1700000017, 10), 1700000010);
        assert_eq!(quantize_unix_sec(1700000010, 10), 1700000010);
        assert_eq!(quantize_unix_sec(1700000019, 10), 1700000010);
    }
}
