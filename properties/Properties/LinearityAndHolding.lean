import Properties.Spec

namespace Properties

open Aeneas Aeneas.Std Result virtuoso_policy

def Prop_StartingNeverReadyBeforeRelease : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect) (sid : Std.U64) (s s' : Session),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    findSession st sid = some s →
    findSession st' sid = some s' →
    s.phase = SessionPhase.Starting →
    s'.phase = SessionPhase.Ready →
    ∃ now : Std.U64,
      ev = PolicyEvent.OpenReleaseTimer sid now ∧
      s.init_done = true ∧
      s.open_failed = false ∧
      s.open_release_ms.val ≤ now.val

def Prop_HoldingNeverReadyBeforeRelease : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect) (sid : Std.U64) (s s' : Session),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    findSession st sid = some s →
    findSession st' sid = some s' →
    s.phase = SessionPhase.Holding →
    s'.phase = SessionPhase.Ready →
    ∃ now : Std.U64,
      ev = PolicyEvent.TurnReleaseTimer sid now ∧
      s.turn_release_ms.val ≤ now.val

def Prop_PrematureRequestDuringHoldingIsBusy : Prop :=
  ∀ (st st' : PolicyState) (conn sid now : Std.U64) (payload : alloc.vec.Vec Std.U8)
    (eff : PolicyEffect) (s : Session),
    WellFormed st →
    findSession st sid = some s →
    s.owner_conn = conn →
    (s.phase = SessionPhase.Starting ∨ s.phase = SessionPhase.Running ∨
     s.phase = SessionPhase.Waiting ∨ s.phase = SessionPhase.Holding) →
    PolicyState.step st (PolicyEvent.ClientRequest conn sid now payload) = ok (eff, st') →
    eff = PolicyEffect.EmitBusy conn sid ∧ st' = st

def Prop_ClosedIsAbsorbing : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect) (sid : Std.U64) (s s' : Session),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    findSession st sid = some s →
    findSession st' sid = some s' →
    s.phase = SessionPhase.Closed →
    s'.phase = SessionPhase.Closed ∧ s'.active_invocation.val = 0 ∧ s'.active_job.val = 0

def Prop_JobCompletionConsumedOnce : Prop :=
  ∀ (st st1 st2 : PolicyState) (sid jid now1 now2 tok1 tok2 : Std.U64) (ok1 ok2 : Bool)
    (resp1 resp2 : alloc.vec.Vec Std.U8) (eff1 eff2 : PolicyEffect),
    WellFormed st →
    PolicyState.step st (PolicyEvent.InferComplete sid jid now1 tok1 ok1 resp1) = ok (eff1, st1) →
    (∃ r, eff1 = PolicyEffect.Rejected r) = False →
    PolicyState.step st1 (PolicyEvent.InferComplete sid jid now2 tok2 ok2 resp2) = ok (eff2, st2) →
    ∃ r, eff2 = PolicyEffect.Rejected r

def Prop_InvocationConsumedOnReleaseOrClose : Prop :=
  ∀ (st st1 st2 : PolicyState) (sid inv now1 now2 fuel : Std.U64) (act : UntrustedAction)
    (evClose : PolicyEvent) (eff1 eff2 : PolicyEffect),
    WellFormed st →
    (evClose = PolicyEvent.TurnReleaseTimer sid now1 ∨
     evClose = PolicyEvent.ForceCloseSession sid) →
    PolicyState.step st evClose = ok (eff1, st1) →
    (∃ r, eff1 = PolicyEffect.Rejected r) = False →
    PolicyState.step st1 (PolicyEvent.ExecutorAction sid inv now2 fuel act) = ok (eff2, st2) →
    ∃ r, eff2 = PolicyEffect.Rejected r

def Prop_MonotonicIds : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    st.next_session_id.val ≤ st'.next_session_id.val ∧
    st.next_invocation_id.val ≤ st'.next_invocation_id.val ∧
    st.next_job_id.val ≤ st'.next_job_id.val

end Properties
