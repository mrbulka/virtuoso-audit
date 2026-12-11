use crate::{
    PolicyEffect, PolicyState, RejectReason, SessionPhase, TerminalKind, UntrustedAction,
};
use crate::helpers::{
    ceil_div, find_session_idx, find_worker_idx,
    is_phase_closed, is_phase_holding, is_phase_running, is_phase_waiting,
};

pub fn close_at(st: &mut PolicyState, idx: usize) {
    let s = &mut st.sessions[idx];
    s.phase = SessionPhase::Closed;
    s.active_invocation = 0;
    s.active_job = 0;
    s.state_buf = Vec::new();
    s.pending_reply = Vec::new();
}

pub fn executor_action(st: &mut PolicyState, session_id: u64, invocation_id: u64, now_ms: u64, fuel_used: u64, action: UntrustedAction) -> PolicyEffect {
    let idx = match find_session_idx(&st.sessions, session_id) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if !is_phase_running(st.sessions[idx].phase) {
        return PolicyEffect::Rejected(RejectReason::InvalidPhase);
    }
    if invocation_id == 0 || st.sessions[idx].active_invocation != invocation_id {
        return PolicyEffect::Rejected(RejectReason::StaleInvocation);
    }
    let worker_idx = match find_worker_idx(&st.workers, st.sessions[idx].provider_id, &st.sessions[idx].worker_digest) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    let worker_max_turn_fuel = st.workers[worker_idx].max_turn_fuel;
    let old_turn_fuel = st.sessions[idx].turn_fuel;
    let old_seg_fuel = st.sessions[idx].segment_fuel;
    let reserved_rate = st.sessions[idx].reserved_rate;
    let q_eff = match fuel_used.checked_add(st.cfg.ipc_overhead_fuel) {
        None => return apply_fault(st, idx, session_id),
        Some(v) => v,
    };
    let new_turn_fuel = match old_turn_fuel.checked_add(q_eff) {
        None => return apply_fault(st, idx, session_id),
        Some(v) => v,
    };
    if new_turn_fuel > worker_max_turn_fuel {
        return apply_fault(st, idx, session_id);
    }
    let new_seg_fuel = match old_seg_fuel.checked_add(q_eff) {
        None => return apply_fault(st, idx, session_id),
        Some(v) => v,
    };
    match action {
        UntrustedAction::Yielded => {
            let seg_sum = match new_seg_fuel.checked_add(st.cfg.quantum_fuel) {
                None => return apply_fault(st, idx, session_id),
                Some(v) => v,
            };
            let seg_plus_ipc = match seg_sum.checked_add(st.cfg.ipc_overhead_fuel) {
                None => return apply_fault(st, idx, session_id),
                Some(v) => v,
            };
            let exec_ms = match ceil_div(seg_plus_ipc, reserved_rate) {
                None => return apply_fault(st, idx, session_id),
                Some(v) => v,
            };
            let seg_start = st.sessions[idx].segment_start_ms;
            let d1 = match seg_start.checked_add(st.cfg.turn_base_ms) {
                None => return apply_fault(st, idx, session_id),
                Some(v) => v,
            };
            let deadline_ms = match d1.checked_add(exec_ms) {
                None => return apply_fault(st, idx, session_id),
                Some(v) => v,
            };
            let s = &mut st.sessions[idx];
            s.turn_fuel = new_turn_fuel;
            s.segment_fuel = new_seg_fuel;
            PolicyEffect::DispatchNextQuantum { session_id, invocation_id, deadline_ms }
        }
        UntrustedAction::GetState => {
            let s = &mut st.sessions[idx];
            s.turn_fuel = new_turn_fuel;
            s.segment_fuel = new_seg_fuel;
            let state = s.state_buf.clone();
            PolicyEffect::DeliverState { session_id, invocation_id, state }
        }
        UntrustedAction::PutState(bytes) => {
            if bytes.len() > st.cfg.max_state_bytes as usize {
                return apply_fault(st, idx, session_id);
            }
            let s = &mut st.sessions[idx];
            s.turn_fuel = new_turn_fuel;
            s.segment_fuel = new_seg_fuel;
            s.state_buf = bytes;
            PolicyEffect::DeliverStateOk { session_id, invocation_id }
        }
        UntrustedAction::Infer { endpoint_id, model_id, max_tokens, prompt } => {
            let token_budget = st.sessions[idx].token_budget;
            let tokens_used = st.sessions[idx].tokens_used;
            if endpoint_id > st.cfg.max_allowed_endpoint_id || model_id > st.cfg.max_allowed_model_id {
                return apply_fault(st, idx, session_id);
            }
            let new_tokens = match tokens_used.checked_add(max_tokens) {
                None => return apply_fault(st, idx, session_id),
                Some(v) => v,
            };
            if new_tokens > token_budget {
                return apply_fault(st, idx, session_id);
            }
            if st.next_job_id == 0 || st.next_job_id == u64::MAX {
                return apply_fault(st, idx, session_id);
            }
            let job_id = st.next_job_id;
            st.next_job_id += 1;
            let s = &mut st.sessions[idx];
            s.turn_fuel = new_turn_fuel;
            s.segment_fuel = new_seg_fuel;
            s.active_job = job_id;
            s.infer_start_ms = now_ms;
            s.phase = SessionPhase::Waiting;
            PolicyEffect::DispatchInfer { session_id, job_id, endpoint_id, model_id, max_tokens, prompt }
        }
        UntrustedAction::Reply(bytes) => apply_terminal(st, idx, session_id, TerminalKind::Reply, bytes, new_turn_fuel),
        UntrustedAction::Done => apply_terminal(st, idx, session_id, TerminalKind::Done, Vec::new(), new_turn_fuel),
        UntrustedAction::Trap => apply_fault(st, idx, session_id),
    }
}

pub fn apply_terminal(st: &mut PolicyState, idx: usize, session_id: u64, kind: TerminalKind, reply: Vec<u8>, new_turn_fuel: u64) -> PolicyEffect {
    let turn_start_ms = st.sessions[idx].turn_start_ms;
    let infer_wait_total_ms = st.sessions[idx].infer_wait_total_ms;
    let reserved_rate = st.sessions[idx].reserved_rate;
    let exec_ms = match ceil_div(new_turn_fuel, reserved_rate) {
        None => return apply_fault(st, idx, session_id),
        Some(v) => v,
    };
    let r1 = match turn_start_ms.checked_add(infer_wait_total_ms) {
        None => return apply_fault(st, idx, session_id),
        Some(v) => v,
    };
    let r2 = match r1.checked_add(st.cfg.turn_base_ms) {
        None => return apply_fault(st, idx, session_id),
        Some(v) => v,
    };
    let release_ms = match r2.checked_add(exec_ms) {
        None => return apply_fault(st, idx, session_id),
        Some(v) => v,
    };
    let s = &mut st.sessions[idx];
    s.turn_fuel = new_turn_fuel;
    s.turn_release_ms = release_ms;
    s.pending_terminal = kind;
    s.pending_reply = reply;
    s.phase = SessionPhase::Holding;
    PolicyEffect::ScheduleTurnRelease { session_id, release_ms }
}

pub fn apply_fault(st: &mut PolicyState, idx: usize, session_id: u64) -> PolicyEffect {
    let turn_start_ms = st.sessions[idx].turn_start_ms;
    let infer_wait_total_ms = st.sessions[idx].infer_wait_total_ms;
    let reserved_rate = st.sessions[idx].reserved_rate;
    let turn_fuel = st.sessions[idx].turn_fuel;
    let exec_ms = match ceil_div(turn_fuel, reserved_rate) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let r1 = match turn_start_ms.checked_add(infer_wait_total_ms) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let r2 = match r1.checked_add(st.cfg.turn_base_ms) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let release_ms = match r2.checked_add(exec_ms) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let s = &mut st.sessions[idx];
    s.turn_release_ms = release_ms;
    s.pending_terminal = TerminalKind::Fault;
    s.pending_reply = Vec::new();
    s.phase = SessionPhase::Holding;
    PolicyEffect::ScheduleTurnRelease { session_id, release_ms }
}

pub fn infer_complete(st: &mut PolicyState, session_id: u64, job_id: u64, now_ms: u64, tokens_consumed: u64, ok: bool, response: Vec<u8>) -> PolicyEffect {
    let idx = match find_session_idx(&st.sessions, session_id) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if !is_phase_waiting(st.sessions[idx].phase) {
        return PolicyEffect::Rejected(RejectReason::InvalidPhase);
    }
    if job_id == 0 || st.sessions[idx].active_job != job_id {
        return PolicyEffect::Rejected(RejectReason::StaleJob);
    }
    let token_budget = st.sessions[idx].token_budget;
    let tokens_used = st.sessions[idx].tokens_used;
    let new_tokens = match tokens_used.checked_add(tokens_consumed) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    if new_tokens > token_budget {
        close_at(st, idx);
        return PolicyEffect::KillExecutor { session_id };
    }
    let infer_start_ms = st.sessions[idx].infer_start_ms;
    let d_inf = now_ms.saturating_sub(infer_start_ms);
    let infer_wait_total_ms = match st.sessions[idx].infer_wait_total_ms.checked_add(d_inf) {
        None => { close_at(st, idx); return PolicyEffect::KillExecutor { session_id }; }
        Some(v) => v,
    };
    let s = &mut st.sessions[idx];
    let active_invocation = s.active_invocation;
    s.active_job = 0;
    s.tokens_used = new_tokens;
    s.infer_wait_total_ms = infer_wait_total_ms;
    s.segment_fuel = 0;
    s.segment_start_ms = now_ms;
    s.phase = SessionPhase::Running;
    PolicyEffect::DeliverInferResult { session_id, invocation_id: active_invocation, ok, response }
}

#[allow(clippy::mem_replace_with_default)]
pub fn turn_release_timer(st: &mut PolicyState, session_id: u64, now_ms: u64) -> PolicyEffect {
    let idx = match find_session_idx(&st.sessions, session_id) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if !is_phase_holding(st.sessions[idx].phase) {
        return PolicyEffect::Rejected(RejectReason::InvalidPhase);
    }
    if now_ms < st.sessions[idx].turn_release_ms {
        return PolicyEffect::Rejected(RejectReason::NotReadyYet);
    }
    let pending_terminal = st.sessions[idx].pending_terminal;
    let owner_conn = st.sessions[idx].owner_conn;
    match pending_terminal {
        TerminalKind::None => PolicyEffect::Rejected(RejectReason::InvalidPhase),
        TerminalKind::Fault => {
            close_at(st, idx);
            PolicyEffect::EmitFaultAndClose { conn_id: owner_conn, session_id }
        }
        TerminalKind::Done => {
            let s = &mut st.sessions[idx];
            s.active_invocation = 0;
            s.active_job = 0;
            s.phase = SessionPhase::Ready;
            PolicyEffect::EmitDone { conn_id: owner_conn, session_id }
        }
        TerminalKind::Reply => {
            let s = &mut st.sessions[idx];
            let payload = core::mem::replace(&mut s.pending_reply, Vec::new());
            s.active_invocation = 0;
            s.active_job = 0;
            s.phase = SessionPhase::Ready;
            PolicyEffect::EmitReply { conn_id: owner_conn, session_id, payload }
        }
    }
}

pub fn close_session(st: &mut PolicyState, conn_id: u64, session_id: u64) -> PolicyEffect {
    let idx = match find_session_idx(&st.sessions, session_id) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if st.sessions[idx].owner_conn != conn_id {
        return PolicyEffect::Rejected(RejectReason::Unauthorized);
    }
    if is_phase_closed(st.sessions[idx].phase) {
        return PolicyEffect::Rejected(RejectReason::SessionClosed);
    }
    close_at(st, idx);
    PolicyEffect::KillExecutor { session_id }
}

pub fn force_close_session(st: &mut PolicyState, session_id: u64) -> PolicyEffect {
    let idx = match find_session_idx(&st.sessions, session_id) {
        None => return PolicyEffect::Rejected(RejectReason::NotFound),
        Some(i) => i,
    };
    if is_phase_closed(st.sessions[idx].phase) {
        return PolicyEffect::Rejected(RejectReason::SessionClosed);
    }
    close_at(st, idx);
    PolicyEffect::KillExecutor { session_id }
}
