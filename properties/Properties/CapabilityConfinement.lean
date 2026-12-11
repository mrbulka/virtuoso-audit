import Properties.Spec

namespace Properties

open Aeneas Aeneas.Std Result virtuoso_policy

def Prop_ClientEffectsRouteOnlyToOwner : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    match eff with
    | PolicyEffect.EmitOpenAck conn sid
    | PolicyEffect.EmitOpenFailed conn sid
    | PolicyEffect.EmitBusy conn sid
    | PolicyEffect.EmitReply conn sid _
    | PolicyEffect.EmitDone conn sid
    | PolicyEffect.EmitFaultAndClose conn sid =>
      ∃ s : Session, findSession st sid = some s ∧ s.owner_conn = conn
    | _ => True

def Prop_InferApprovedAndWithinBudget : Prop :=
  ∀ (st st' : PolicyState) (sid inv now fuel : Std.U64) (act : UntrustedAction)
    (jid maxTok : Std.U64) (ep model : Std.U32) (prompt : alloc.vec.Vec Std.U8),
    WellFormed st →
    PolicyState.step st (PolicyEvent.ExecutorAction sid inv now fuel act) =
      ok (PolicyEffect.DispatchInfer sid jid ep model maxTok prompt, st') →
    ep.val ≤ st.cfg.max_allowed_endpoint_id.val ∧
    model.val ≤ st.cfg.max_allowed_model_id.val ∧
    ∃ s : Session,
      findSession st sid = some s ∧
      s.tokens_used.val + maxTok.val ≤ s.token_budget.val

def Prop_ExecutorActionCannotMutateOtherSession : Prop :=
  ∀ (st st' : PolicyState) (sidA sidB inv now fuel : Std.U64) (act : UntrustedAction)
    (eff : PolicyEffect),
    WellFormed st →
    sidA ≠ sidB →
    PolicyState.step st (PolicyEvent.ExecutorAction sidA inv now fuel act) = ok (eff, st') →
    findSession st' sidB = findSession st sidB

end Properties
