use crate::{Digest, Session, SessionPhase, WorkerEntry};

pub fn is_active(phase: SessionPhase) -> bool {
    !matches!(phase, SessionPhase::Closed)
}

pub fn is_phase_starting(phase: SessionPhase) -> bool {
    matches!(phase, SessionPhase::Starting)
}

pub fn is_phase_running(phase: SessionPhase) -> bool {
    matches!(phase, SessionPhase::Running)
}

pub fn is_phase_waiting(phase: SessionPhase) -> bool {
    matches!(phase, SessionPhase::Waiting)
}

pub fn is_phase_holding(phase: SessionPhase) -> bool {
    matches!(phase, SessionPhase::Holding)
}

pub fn is_phase_closed(phase: SessionPhase) -> bool {
    matches!(phase, SessionPhase::Closed)
}

pub fn find_worker_idx(workers: &[WorkerEntry], provider_id: u64, digest: &Digest) -> Option<usize> {
    let mut i = 0usize;
    while i < workers.len() {
        let w = &workers[i];
        if w.provider_id == provider_id && w.digest == *digest {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn find_session_idx(sessions: &[Session], session_id: u64) -> Option<usize> {
    let mut i = 0usize;
    while i < sessions.len() {
        if sessions[i].session_id == session_id {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn digest_exists(workers: &[WorkerEntry], digest: &Digest) -> bool {
    let mut i = 0usize;
    while i < workers.len() {
        if workers[i].digest == *digest {
            return true;
        }
        i += 1;
    }
    false
}

pub fn provider_worker_count(workers: &[WorkerEntry], provider_id: u64) -> usize {
    let mut count = 0usize;
    let mut i = 0usize;
    while i < workers.len() {
        if workers[i].provider_id == provider_id {
            count += 1;
        }
        i += 1;
    }
    count
}

pub fn active_session_count(sessions: &[Session]) -> usize {
    let mut count = 0usize;
    let mut i = 0usize;
    while i < sessions.len() {
        if is_active(sessions[i].phase) {
            count += 1;
        }
        i += 1;
    }
    count
}

#[allow(clippy::question_mark)]
pub fn core_reserved_rate(sessions: &[Session], core_id: u32) -> Option<u64> {
    let mut total: u64 = 0;
    let mut i = 0usize;
    while i < sessions.len() {
        let s = &sessions[i];
        if is_active(s.phase) && s.assigned_core == core_id {
            total = match total.checked_add(s.reserved_rate) {
                None => return None,
                Some(v) => v,
            };
        }
        i += 1;
    }
    Some(total)
}

#[allow(clippy::question_mark)]
pub fn total_reserved_ram(sessions: &[Session]) -> Option<u64> {
    let mut total: u64 = 0;
    let mut i = 0usize;
    while i < sessions.len() {
        if is_active(sessions[i].phase) {
            total = match total.checked_add(sessions[i].reserved_ram_mb) {
                None => return None,
                Some(v) => v,
            };
        }
        i += 1;
    }
    Some(total)
}

pub fn ceil_div(a: u64, b: u64) -> Option<u64> {
    if b == 0 {
        return None;
    }
    let rem = a % b;
    let base = a / b;
    if rem == 0 { Some(base) } else { base.checked_add(1) }
}
