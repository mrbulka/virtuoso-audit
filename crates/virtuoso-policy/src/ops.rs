use crate::{
    Digest, PolicyEffect, PolicyEvent, PolicyState, RejectReason, Session,
    SessionPhase, TerminalKind, WorkerEntry,
};
use crate::helpers::{
    active_session_count, ceil_div, core_reserved_rate, digest_exists,
    find_session_idx, find_worker_idx, is_phase_starting,
    provider_worker_count, total_reserved_ram,
};
use crate::actions::{
    close_at, close_session, executor_action, force_close_session, infer_complete, turn_release_timer,
};

pub fn step(st: &mut PolicyState, event: PolicyEvent) -> PolicyEffect {
    match event {
        PolicyEvent::DeployWorker { provider_id, digest, artifact_bytes, max_ram_mb, max_turn_fuel } =>
            deploy_worker(st, provider_id, digest, artifact_bytes, max_ram_mb, max_turn_fuel),
        PolicyEvent::OpenSession { conn_id, provider_id, digest, requested_core, requested_rate, requested_ram_mb, requested_tokens, now_ms } =>
            open_session(st, conn_id, provider_id, digest, requested_core, requested_rate, requested_ram_mb, requested_tokens, now_ms),
        PolicyEvent::ExecutorInitDone { session_id, init_fuel, ok } =>
            executor_init_done(st, session_id, init_fuel, ok),
        PolicyEvent::OpenReleaseTimer { session_id, now_ms } =>
            open_release_timer(st, session_id, now_ms),
        PolicyEvent::ClientRequest { conn_id, session_id, now_ms, payload } =>
            client_request(st, conn_id, session_id, now_ms, payload),
        PolicyEvent::ExecutorAction { session_id, invocation_id, now_ms, fuel_used, action } =>
            executor_action(st, session_id, invocation_id, now_ms, fuel_used, action),
        PolicyEvent::InferComplete { session_id, job_id, now_ms, tokens_consumed, ok, response } =>
            infer_complete(st, session_id, job_id, now_ms, tokens_consumed, ok, response),
        PolicyEvent::TurnReleaseTimer { session_id, now_ms } =>
            turn_release_timer(st, session_id, now_ms),
        PolicyEvent::CloseSession { conn_id, session_id } =>
            close_session(st, conn_id, session_id),
        PolicyEvent::ForceCloseSession { session_id } =>
            force_close_session(st, session_id),
    }
}

fn deploy_worker(st: &mut PolicyState, provider_id: u64, digest: Digest, artifact_bytes: u64, max_ram_mb: u64, max_turn_fuel: u64) -> PolicyEffect {
    if provider_id == 0 || artifact_bytes == 0 || max_ram_mb == 0 || max_turn_fuel == 0 {
        return PolicyEffect::Rejected(RejectReason::InvalidInput);
    }
    if max_ram_mb > st.cfg.max_total_ram_mb || max_turn_fuel > st.cfg.max_turn_fuel {
        return PolicyEffect::Rejected(RejectReason::InvalidInput);
    }
    if digest_exists(&st.workers, &digest) {
        return PolicyEffect::Rejected(RejectReason::AlreadyExists);
    }
    if st.workers.len() >= st.cfg.max_total_workers as usize {
        return PolicyEffect::Rejected(RejectReason::CapacityFull);
    }
    if provider_worker_count(&st.workers, provider_id) >= st.cfg.max_workers_per_provider as usize {
        return PolicyEffect::Rejected(RejectReason::QuotaExceeded);
    }
    st.workers.push(WorkerEntry { provider_id, digest, artifact_bytes, max_ram_mb, max_turn_fuel });
    PolicyEffect::WorkerDeployed { provider_id, digest }
}

#[allow(clippy::too_many_arguments)]
fn open_session(st: &mut PolicyState, conn_id: u64, provider_id: u64, digest: Digest, requested_core: u32, requested_rate: u64, requested_ram_mb: u64, requested_tokens: u64, now_ms: u64) -> PolicyEffect {
    if conn_id == 0 || requested_rate == 0 || requested_ram_mb == 0 {
        return PolicyEffect::Rejected(RejectReason::InvalidInput);
    }
    if requested_rate > st.cfg.single_core_rate_cap || requested_core >= st.cfg.num_cores {
        return PolicyEffect::Rejected(RejectReason::InvalidInput);
    }
    if requested_tokens > st.cfg.max_infer_tokens {
        return PolicyEffect::Rejected(RejectReason::InvalidInput);
    }
    let worker_idx = match find_worker_idx(&st.workers, provider_id, &digest) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if requested_ram_mb > st.workers[worker_idx].max_ram_mb {
        return PolicyEffect::Rejected(RejectReason::InvalidInput);
    }
    if active_session_count(&st.sessions) >= st.cfg.max_sessions as usize {
        return PolicyEffect::Rejected(RejectReason::CapacityFull);
    }
    let core_rate = match core_reserved_rate(&st.sessions, requested_core) {
        None => return PolicyEffect::Rejected(RejectReason::Overflow),
        Some(r) => r,
    };
    let new_core_rate = match core_rate.checked_add(requested_rate) {
        None => return PolicyEffect::Rejected(RejectReason::Overflow),
        Some(v) => v,
    };
    if new_core_rate > st.cfg.per_core_rate_cap {
        return PolicyEffect::Rejected(RejectReason::QuotaExceeded);
    }
    let total_ram = match total_reserved_ram(&st.sessions) {
        None => return PolicyEffect::Rejected(RejectReason::Overflow),
        Some(r) => r,
    };
    let new_total_ram = match total_ram.checked_add(requested_ram_mb) {
        None => return PolicyEffect::Rejected(RejectReason::Overflow),
        Some(v) => v,
    };
    if new_total_ram > st.cfg.max_total_ram_mb {
        return PolicyEffect::Rejected(RejectReason::QuotaExceeded);
    }
    if st.next_session_id == 0 || st.next_session_id == u64::MAX {
        return PolicyEffect::Rejected(RejectReason::Overflow);
    }
    let session_id = st.next_session_id;
    st.next_session_id += 1;
    let worker_digest = st.workers[worker_idx].digest;
    st.sessions.push(Session {
        session_id,
        owner_conn: conn_id,
        provider_id,
        worker_digest,
        assigned_core: requested_core,
        reserved_rate: requested_rate,
        reserved_ram_mb: requested_ram_mb,
        token_budget: requested_tokens,
        phase: SessionPhase::Starting,
        init_done: false,
        open_failed: false,
        open_start_ms: now_ms,
        open_release_ms: now_ms,
        active_invocation: 0,
        active_job: 0,
        turn_start_ms: 0,
        segment_start_ms: 0,
        segment_fuel: 0,
        turn_fuel: 0,
        infer_wait_total_ms: 0,
        infer_start_ms: 0,
        turn_release_ms: 0,
        tokens_used: 0,
        pending_terminal: TerminalKind::None,
        pending_reply: Vec::new(),
        state_buf: Vec::new(),
    });
    PolicyEffect::SpawnExecutor { session_id, assigned_core: requested_core, provider_id, digest: worker_digest }
}

fn executor_init_done(st: &mut PolicyState, session_id: u64, init_fuel: u64, ok: bool) -> PolicyEffect {
    let idx = match find_session_idx(&st.sessions, session_id) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if !is_phase_starting(st.sessions[idx].phase) || st.sessions[idx].init_done {
        return PolicyEffect::Rejected(RejectReason::InvalidPhase);
    }
    let worker_idx = match find_worker_idx(&st.workers, st.sessions[idx].provider_id, &st.sessions[idx].worker_digest) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    let artifact_bytes = st.workers[worker_idx].artifact_bytes;
    let open_start_ms = st.sessions[idx].open_start_ms;
    let reserved_rate = st.sessions[idx].reserved_rate;
    let load_ms = match ceil_div(artifact_bytes, st.cfg.load_bytes_per_ms) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let q_total = match init_fuel.checked_add(st.cfg.ipc_overhead_fuel) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let exec_ms = match ceil_div(q_total, reserved_rate) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let r1 = match open_start_ms.checked_add(st.cfg.open_base_ms) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let r2 = match r1.checked_add(load_ms) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let release_ms = match r2.checked_add(exec_ms) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let s = &mut st.sessions[idx];
    s.init_done = true;
    s.open_failed = !ok;
    s.open_release_ms = release_ms;
    PolicyEffect::ScheduleOpenRelease { session_id, release_ms }
}

fn open_release_timer(st: &mut PolicyState, session_id: u64, now_ms: u64) -> PolicyEffect {
    let idx = match find_session_idx(&st.sessions, session_id) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if !is_phase_starting(st.sessions[idx].phase) || !st.sessions[idx].init_done {
        return PolicyEffect::Rejected(RejectReason::InvalidPhase);
    }
    if now_ms < st.sessions[idx].open_release_ms {
        return PolicyEffect::Rejected(RejectReason::NotReadyYet);
    }
    let owner_conn = st.sessions[idx].owner_conn;
    let open_failed = st.sessions[idx].open_failed;
    if open_failed {
        close_at(st, idx);
        PolicyEffect::EmitOpenFailed { conn_id: owner_conn, session_id }
    } else {
        st.sessions[idx].phase = SessionPhase::Ready;
        PolicyEffect::EmitOpenAck { conn_id: owner_conn, session_id }
    }
}

fn client_request(st: &mut PolicyState, conn_id: u64, session_id: u64, now_ms: u64, payload: Vec<u8>) -> PolicyEffect {
    let idx = match find_session_idx(&st.sessions, session_id) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if st.sessions[idx].owner_conn != conn_id {
        return PolicyEffect::Rejected(RejectReason::Unauthorized);
    }
    match st.sessions[idx].phase {
        SessionPhase::Closed => return PolicyEffect::Rejected(RejectReason::SessionClosed),
        SessionPhase::Starting | SessionPhase::Running | SessionPhase::Waiting | SessionPhase::Holding =>
            return PolicyEffect::EmitBusy { conn_id, session_id },
        SessionPhase::Ready => {}
    }
    if st.next_invocation_id == 0 || st.next_invocation_id == u64::MAX {
        return PolicyEffect::Rejected(RejectReason::Overflow);
    }
    let invocation_id = st.next_invocation_id;
    let reserved_rate = st.sessions[idx].reserved_rate;
    let quantum_sum = match st.cfg.quantum_fuel.checked_add(st.cfg.ipc_overhead_fuel) {
        None => return PolicyEffect::Rejected(RejectReason::Overflow),
        Some(v) => v,
    };
    let exec_ms = match ceil_div(quantum_sum, reserved_rate) {
        None => return PolicyEffect::Rejected(RejectReason::Overflow),
        Some(v) => v,
    };
    let d1 = match now_ms.checked_add(st.cfg.turn_base_ms) {
        None => return PolicyEffect::Rejected(RejectReason::Overflow),
        Some(v) => v,
    };
    let deadline_ms = match d1.checked_add(exec_ms) {
        None => return PolicyEffect::Rejected(RejectReason::Overflow),
        Some(v) => v,
    };
    st.next_invocation_id += 1;
    let s = &mut st.sessions[idx];
    s.active_invocation = invocation_id;
    s.active_job = 0;
    s.turn_fuel = 0;
    s.segment_fuel = 0;
    s.infer_wait_total_ms = 0;
    s.turn_start_ms = now_ms;
    s.segment_start_ms = now_ms;
    s.pending_terminal = TerminalKind::None;
    s.pending_reply = Vec::new();
    s.phase = SessionPhase::Running;
    PolicyEffect::DispatchStep { session_id, invocation_id, deadline_ms, payload }
}
