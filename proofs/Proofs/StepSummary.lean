import Proofs.StateLemmas

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

def ClientEffectRoutes (st : PolicyState) (eff : PolicyEffect) : Prop :=
  match eff with
  | PolicyEffect.EmitOpenAck conn sid
  | PolicyEffect.EmitOpenFailed conn sid
  | PolicyEffect.EmitBusy conn sid
  | PolicyEffect.EmitReply conn sid _
  | PolicyEffect.EmitDone conn sid
  | PolicyEffect.EmitFaultAndClose conn sid =>
    ∃ s : Session, findSession st sid = some s ∧ s.owner_conn = conn
  | _ => True

def StepSummary (st st' : PolicyState) (ev : PolicyEvent) (eff : PolicyEffect) : Prop :=
  WellFormed st' ∧
  (∀ w, w ∈ st.workers.val → w ∈ st'.workers.val) ∧
  (∀ pid, providerWorkerCount st' pid ≤ st.cfg.max_workers_per_provider.val) ∧
  st.next_session_id.val ≤ st'.next_session_id.val ∧
  st.next_invocation_id.val ≤ st'.next_invocation_id.val ∧
  st.next_job_id.val ≤ st'.next_job_id.val ∧
  (∀ sid s, findSession st sid = some s →
    ∃ s', findSession st' sid = some s' ∧ sessionImmutableEq s s') ∧
  (∀ sidA sidB, eventTargetSession ev = some sidA → sidA ≠ sidB →
    findSession st' sidB = findSession st sidB) ∧
  (∀ sid s s', findSession st sid = some s → findSession st' sid = some s' →
    s.phase = SessionPhase.Closed →
    s'.phase = SessionPhase.Closed ∧ s'.active_invocation.val = 0 ∧ s'.active_job.val = 0) ∧
  (∀ sid s s', findSession st sid = some s → findSession st' sid = some s' →
    s.phase = SessionPhase.Starting → s'.phase = SessionPhase.Ready →
    ∃ now, ev = PolicyEvent.OpenReleaseTimer sid now ∧
      s.init_done = true ∧ s.open_failed = false ∧ s.open_release_ms.val ≤ now.val) ∧
  (∀ sid s s', findSession st sid = some s → findSession st' sid = some s' →
    s.phase = SessionPhase.Holding → s'.phase = SessionPhase.Ready →
    ∃ now, ev = PolicyEvent.TurnReleaseTimer sid now ∧ s.turn_release_ms.val ≤ now.val) ∧
  ClientEffectRoutes st eff

theorem sessionImmutableEq_refl (s : Session) : sessionImmutableEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stepSummary_noop {st : PolicyState} (hwf : WellFormed st)
    (ev : PolicyEvent) (eff : PolicyEffect) (hroute : ClientEffectRoutes st eff) :
    StepSummary st st ev eff := by
  refine ⟨hwf, fun _ h => h, hwf.2.2.2.2.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    fun sid s h => ⟨s, h, sessionImmutableEq_refl s⟩,
    fun _ _ _ _ => rfl, ?_, ?_, ?_, hroute⟩
  · intro sid s s' h1 h2 hcl
    rw [h1] at h2
    cases h2
    have hmem : s ∈ st.sessions.val := List.mem_of_find?_eq_some h1
    have hs := hwf.2.2.2.2.2.2.2.2.2.1 s hmem
    exact ⟨hcl, hs.2.2.2.2.2.2.2.2 hcl⟩
  · intro sid s s' h1 h2 hst hr
    rw [h1] at h2
    cases h2
    rw [hst] at hr
    cases hr
  · intro sid s s' h1 h2 hh hr
    rw [h1] at h2
    cases h2
    rw [hh] at hr
    cases hr

theorem stepSummary_set_session {st : PolicyState} (hwf : WellFormed st)
    {ev : PolicyEvent} {eff : PolicyEffect}
    {idx : Std.Usize} (hi : idx.val < st.sessions.val.length) {s' : Session}
    (htgt : eventTargetSession ev = some (st.sessions.val[idx.val]'hi).session_id)
    (himm : sessionImmutableEq (st.sessions.val[idx.val]'hi) s')
    (hact : isActivePhase s'.phase = true → isActivePhase (st.sessions.val[idx.val]'hi).phase = true)
    (htok : s'.tokens_used.val ≤ s'.token_budget.val)
    (hbuf : s'.state_buf.val.length ≤ st.cfg.max_state_bytes.val)
    (hcls : s'.phase = SessionPhase.Closed → s'.active_invocation.val = 0 ∧ s'.active_job.val = 0)
    {nsid ninv njid : Std.U64}
    (hnsid : st.next_session_id.val ≤ nsid.val)
    (hninv : st.next_invocation_id.val ≤ ninv.val)
    (hnjid : st.next_job_id.val ≤ njid.val)
    (hclosed : (st.sessions.val[idx.val]'hi).phase = SessionPhase.Closed →
      s'.phase = SessionPhase.Closed ∧ s'.active_invocation.val = 0 ∧ s'.active_job.val = 0)
    (hstart : (st.sessions.val[idx.val]'hi).phase = SessionPhase.Starting →
      s'.phase = SessionPhase.Ready →
      ∃ now, ev = PolicyEvent.OpenReleaseTimer (st.sessions.val[idx.val]'hi).session_id now ∧
        (st.sessions.val[idx.val]'hi).init_done = true ∧
        (st.sessions.val[idx.val]'hi).open_failed = false ∧
        (st.sessions.val[idx.val]'hi).open_release_ms.val ≤ now.val)
    (hhold : (st.sessions.val[idx.val]'hi).phase = SessionPhase.Holding →
      s'.phase = SessionPhase.Ready →
      ∃ now, ev = PolicyEvent.TurnReleaseTimer (st.sessions.val[idx.val]'hi).session_id now ∧
        (st.sessions.val[idx.val]'hi).turn_release_ms.val ≤ now.val)
    (hroute : ClientEffectRoutes st eff) :
    StepSummary st { st with
      sessions := st.sessions.set idx s',
      next_session_id := nsid, next_invocation_id := ninv, next_job_id := njid } ev eff := by
  set st' : PolicyState := { st with
    sessions := st.sessions.set idx s',
    next_session_id := nsid, next_invocation_id := ninv, next_job_id := njid }
  have hwf' : WellFormed st' :=
    wellFormed_of_set_session hwf hi himm hact htok hbuf hcls hnsid
  have hsid_eq : s'.session_id = (st.sessions.val[idx.val]'hi).session_id := himm.1.symm
  have hfind_eq : findSession st' (st.sessions.val[idx.val]'hi).session_id = some s' :=
    findSession_set_eq hwf hi hsid_eq nsid ninv njid
  have hfind_ne : ∀ sid, sid ≠ (st.sessions.val[idx.val]'hi).session_id →
      findSession st' sid = findSession st sid :=
    fun sid hne => findSession_set_ne hi hsid_eq hne nsid ninv njid
  refine ⟨hwf', fun _ h => h, hwf.2.2.2.2.2.1, hnsid, hninv, hnjid, ?_, ?_, ?_, ?_, ?_, hroute⟩
  · intro sid s hs
    by_cases heq : sid = (st.sessions.val[idx.val]'hi).session_id
    · subst heq
      have hs0 := findSession_idx_unique hwf hs hi rfl
      subst hs0
      exact ⟨s', hfind_eq, himm⟩
    · rw [hfind_ne sid heq]
      exact ⟨s, hs, sessionImmutableEq_refl s⟩
  · intro sidA sidB ht hne
    rw [htgt] at ht
    cases ht
    exact hfind_ne sidB (Ne.symm hne)
  · intro sid s s0 hs hs0 hcl
    by_cases heq : sid = (st.sessions.val[idx.val]'hi).session_id
    · subst heq
      have h1 := findSession_idx_unique hwf hs hi rfl
      rw [hfind_eq] at hs0
      cases hs0
      subst h1
      exact hclosed hcl
    · rw [hfind_ne sid heq, hs] at hs0
      cases hs0
      have hmem : s ∈ st.sessions.val := List.mem_of_find?_eq_some hs
      exact ⟨hcl, (hwf.2.2.2.2.2.2.2.2.2.1 s hmem).2.2.2.2.2.2.2.2 hcl⟩
  · intro sid s s0 hs hs0 hst hr
    by_cases heq : sid = (st.sessions.val[idx.val]'hi).session_id
    · subst heq
      have h1 := findSession_idx_unique hwf hs hi rfl
      rw [hfind_eq] at hs0
      cases hs0
      subst h1
      exact hstart hst hr
    · rw [hfind_ne sid heq, hs] at hs0
      cases hs0
      rw [hst] at hr
      cases hr
  · intro sid s s0 hs hs0 hh hr
    by_cases heq : sid = (st.sessions.val[idx.val]'hi).session_id
    · subst heq
      have h1 := findSession_idx_unique hwf hs hi rfl
      rw [hfind_eq] at hs0
      cases hs0
      subst h1
      exact hhold hh hr
    · rw [hfind_ne sid heq, hs] at hs0
      cases hs0
      rw [hh] at hr
      cases hr

def closedSession (s : Session) : Session :=
  { s with
    phase := SessionPhase.Closed,
    active_invocation := 0#u64,
    active_job := 0#u64,
    pending_reply := alloc.vec.Vec.new Std.U8,
    state_buf := alloc.vec.Vec.new Std.U8 }

theorem close_at_eq_ok {st st' : PolicyState} {idx : Std.Usize}
    (h : actions.close_at st idx = ok st') :
    ∃ hi : idx.val < st.sessions.val.length,
      st' = { st with sessions := st.sessions.set idx (closedSession (st.sessions.val[idx.val]'hi)) } := by
  unfold actions.close_at at h
  obtain ⟨⟨s, back⟩, hmut, hret⟩ := bind_eq_ok h
  obtain ⟨hi, hs, hback⟩ := vec_index_mut_eq_ok hmut
  have hret' := Result.ok_injective hret
  subst hret'; subst hs; subst hback
  exact ⟨hi, rfl⟩

theorem stepSummary_close_at {st st' : PolicyState} (hwf : WellFormed st)
    {ev : PolicyEvent} {eff : PolicyEffect} {idx : Std.Usize}
    (hclose : actions.close_at st idx = ok st')
    (htgt : ∀ hi : idx.val < st.sessions.val.length,
      eventTargetSession ev = some (st.sessions.val[idx.val]'hi).session_id)
    (hroute : ClientEffectRoutes st eff) :
    StepSummary st st' ev eff := by
  obtain ⟨hi, rfl⟩ := close_at_eq_ok hclose
  have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi) (List.getElem_mem hi)
  exact stepSummary_set_session hwf hi (s' := closedSession (st.sessions.val[idx.val]'hi)) (htgt hi)
    (by simp [closedSession, sessionImmutableEq])
    (fun h => by simp [closedSession, isActivePhase] at h)
    hold.2.2.2.2.2.2.1
    (by simp [closedSession, alloc.vec.Vec.new])
    (fun _ => by simp [closedSession])
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (fun _ => by simp [closedSession])
    (fun _ hr => by cases hr)
    (fun _ hr => by cases hr)
    hroute

end Proofs
