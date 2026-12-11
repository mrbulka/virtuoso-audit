import VirtuosoPolicy

namespace Properties

open Aeneas Aeneas.Std Result virtuoso_policy

def isActivePhase (p : SessionPhase) : Bool :=
  match p with
  | SessionPhase.Closed => false
  | _ => true

def findSession (st : PolicyState) (sid : Std.U64) : Option Session :=
  st.sessions.val.find? (fun s => s.session_id == sid)

def digestEq (a b : Digest) : Bool :=
  a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3

def hasWorker (st : PolicyState) (pid : Std.U64) (d : Digest) : Bool :=
  st.workers.val.any (fun w => w.provider_id == pid && digestEq w.digest d)

def providerWorkerCount (st : PolicyState) (pid : Std.U64) : Nat :=
  (st.workers.val.filter (fun w => w.provider_id == pid)).length

def activeSessionCount (st : PolicyState) : Nat :=
  (st.sessions.val.filter (fun s => isActivePhase s.phase)).length

def coreReservedRate (st : PolicyState) (core : Std.U32) : Nat :=
  (st.sessions.val.filter (fun s => isActivePhase s.phase && s.assigned_core == core)).foldl
    (fun acc s => acc + s.reserved_rate.val) 0

def totalReservedRam (st : PolicyState) : Nat :=
  (st.sessions.val.filter (fun s => isActivePhase s.phase)).foldl
    (fun acc s => acc + s.reserved_ram_mb.val) 0

def sessionImmutableEq (a b : Session) : Prop :=
  a.session_id = b.session_id ∧
  a.owner_conn = b.owner_conn ∧
  a.provider_id = b.provider_id ∧
  a.worker_digest = b.worker_digest ∧
  a.assigned_core = b.assigned_core ∧
  a.reserved_rate = b.reserved_rate ∧
  a.reserved_ram_mb = b.reserved_ram_mb ∧
  a.token_budget = b.token_budget

def eventTargetSession (ev : PolicyEvent) : Option Std.U64 :=
  match ev with
  | PolicyEvent.DeployWorker _ _ _ _ _ => none
  | PolicyEvent.OpenSession _ _ _ _ _ _ _ _ => none
  | PolicyEvent.ExecutorInitDone sid _ _ => some sid
  | PolicyEvent.OpenReleaseTimer sid _ => some sid
  | PolicyEvent.ClientRequest _ sid _ _ => some sid
  | PolicyEvent.ExecutorAction sid _ _ _ _ => some sid
  | PolicyEvent.InferComplete sid _ _ _ _ _ => some sid
  | PolicyEvent.TurnReleaseTimer sid _ => some sid
  | PolicyEvent.CloseSession _ sid => some sid
  | PolicyEvent.ForceCloseSession sid => some sid

def WellFormed (st : PolicyState) : Prop :=
  st.cfg.num_cores.val > 0 ∧
  st.cfg.load_bytes_per_ms.val > 0 ∧
  st.cfg.single_core_rate_cap.val ≤ st.cfg.per_core_rate_cap.val ∧
  st.cfg.max_workers_per_provider.val ≤ st.cfg.max_total_workers.val ∧
  st.workers.val.length ≤ st.cfg.max_total_workers.val ∧
  (∀ pid : Std.U64, providerWorkerCount st pid ≤ st.cfg.max_workers_per_provider.val) ∧
  activeSessionCount st ≤ st.cfg.max_sessions.val ∧
  totalReservedRam st ≤ st.cfg.max_total_ram_mb.val ∧
  (∀ core : Std.U32, core.val < st.cfg.num_cores.val →
    coreReservedRate st core ≤ st.cfg.per_core_rate_cap.val) ∧
  (∀ s : Session, s ∈ st.sessions.val →
    s.session_id.val > 0 ∧
    s.session_id.val < st.next_session_id.val ∧
    s.owner_conn.val > 0 ∧
    s.assigned_core.val < st.cfg.num_cores.val ∧
    s.reserved_rate.val > 0 ∧
    s.reserved_rate.val ≤ st.cfg.single_core_rate_cap.val ∧
    s.tokens_used.val ≤ s.token_budget.val ∧
    s.state_buf.val.length ≤ st.cfg.max_state_bytes.val ∧
    (s.phase = SessionPhase.Closed → s.active_invocation.val = 0 ∧ s.active_job.val = 0)) ∧
  (∀ (i j : Nat) (hi : i < st.sessions.val.length) (hj : j < st.sessions.val.length),
    (st.sessions.val[i]).session_id = (st.sessions.val[j]).session_id → i = j)

end Properties
