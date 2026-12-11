import Properties.Spec

namespace Properties

open Aeneas Aeneas.Std Result virtuoso_policy

def Prop_CrossSessionNonInterference : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect) (sidA sidB : Std.U64),
    WellFormed st →
    eventTargetSession ev = some sidA →
    sidA ≠ sidB →
    PolicyState.step st ev = ok (eff, st') →
    findSession st' sidB = findSession st sidB

def Prop_NewIsWellFormed : Prop :=
  ∀ (cfg : PolicyConfig) (st : PolicyState),
    PolicyState.new cfg = ok (some st) →
    WellFormed st

def Prop_AdmissionInvariantPreserved : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    WellFormed st'

def Prop_TurnReleasePacingBound : Prop :=
  ∀ (st st' : PolicyState) (sid inv now fuel relMs : Std.U64) (act : UntrustedAction) (s s' : Session),
    WellFormed st →
    findSession st sid = some s →
    PolicyState.step st (PolicyEvent.ExecutorAction sid inv now fuel act) =
      ok (PolicyEffect.ScheduleTurnRelease sid relMs, st') →
    findSession st' sid = some s' →
    s'.phase = SessionPhase.Holding ∧
    s'.turn_release_ms = relMs ∧
    s.turn_start_ms.val + s.infer_wait_total_ms.val + st.cfg.turn_base_ms.val ≤ relMs.val

def Prop_FunctionalCoreTransitions : Prop :=
  (∀ (st : PolicyState) (pid art ram fuel : Std.U64) (d : Digest),
    WellFormed st →
    pid.val > 0 → art.val > 0 → ram.val > 0 → fuel.val > 0 →
    ram.val ≤ st.cfg.max_total_ram_mb.val →
    fuel.val ≤ st.cfg.max_turn_fuel.val →
    st.workers.val.length < st.cfg.max_total_workers.val →
    providerWorkerCount st pid < st.cfg.max_workers_per_provider.val →
    (∀ w ∈ st.workers.val, w.digest ≠ d) →
    ∃ st', PolicyState.step st (PolicyEvent.DeployWorker pid d art ram fuel) =
      ok (PolicyEffect.WorkerDeployed pid d, st') ∧ hasWorker st' pid d = true) ∧
  (∀ (st : PolicyState) (conn sid now : Std.U64) (s : Session),
    WellFormed st →
    findSession st sid = some s →
    s.phase = SessionPhase.Starting →
    s.init_done = true →
    s.open_failed = false →
    s.owner_conn = conn →
    s.open_release_ms.val ≤ now.val →
    ∃ st' s',
      PolicyState.step st (PolicyEvent.OpenReleaseTimer sid now) =
        ok (PolicyEffect.EmitOpenAck conn sid, st') ∧
      findSession st' sid = some s' ∧
      s'.phase = SessionPhase.Ready) ∧
  (∀ (st : PolicyState) (conn sid now : Std.U64) (s : Session),
    WellFormed st →
    findSession st sid = some s →
    s.phase = SessionPhase.Holding →
    s.owner_conn = conn →
    s.pending_terminal = TerminalKind.Reply →
    s.turn_release_ms.val ≤ now.val →
    ∃ st' s',
      PolicyState.step st (PolicyEvent.TurnReleaseTimer sid now) =
        ok (PolicyEffect.EmitReply conn sid s.pending_reply, st') ∧
      findSession st' sid = some s' ∧
      s'.phase = SessionPhase.Ready) ∧
  (∀ (st : PolicyState) (sid : Std.U64) (s : Session),
    WellFormed st →
    findSession st sid = some s →
    s.phase ≠ SessionPhase.Closed →
    ∃ st' s',
      PolicyState.step st (PolicyEvent.ForceCloseSession sid) =
        ok (PolicyEffect.KillExecutor sid, st') ∧
      findSession st' sid = some s' ∧
      s'.phase = SessionPhase.Closed)

end Properties
