import Properties.Spec

namespace Properties

open Aeneas Aeneas.Std Result virtuoso_policy

def Prop_SessionImmutableFields : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect) (sid : Std.U64) (s : Session),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    findSession st sid = some s →
    ∃ s' : Session, findSession st' sid = some s' ∧ sessionImmutableEq s s'

def Prop_ClientRequestRequiresOwner : Prop :=
  ∀ (st st' : PolicyState) (conn sid now : Std.U64) (payload : alloc.vec.Vec Std.U8)
    (eff : PolicyEffect) (s : Session),
    WellFormed st →
    findSession st sid = some s →
    s.owner_conn ≠ conn →
    PolicyState.step st (PolicyEvent.ClientRequest conn sid now payload) = ok (eff, st') →
    eff = PolicyEffect.Rejected RejectReason.Unauthorized ∧ st' = st

def Prop_ProviderNoOverwriteOrEvict : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect) (w : WorkerEntry),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    w ∈ st.workers.val →
    w ∈ st'.workers.val

def Prop_ProviderQuotaPreserved : Prop :=
  ∀ (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect) (pid : Std.U64),
    WellFormed st →
    PolicyState.step st ev = ok (eff, st') →
    providerWorkerCount st' pid ≤ st.cfg.max_workers_per_provider.val

end Properties
