import Proofs.ActionsProofs

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem infer_complete_summary {st st' : PolicyState} (hwf : WellFormed st)
    {sid jid now tok : Std.U64} {okFlag : Bool} {resp : alloc.vec.Vec Std.U8} {eff : PolicyEffect}
    (h : actions.infer_complete st sid jid now tok okFlag resp = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.InferComplete sid jid now tok okFlag resp) eff := by
  unfold actions.infer_complete at h
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
  cases oi with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    have htgt : ∀ hi' : idx.val < st.sessions.val.length,
        eventTargetSession (PolicyEvent.InferComplete sid jid now tok okFlag resp) =
          some (st.sessions.val[idx.val]'hi').session_id := fun _ => by simp [eventTargetSession, hsid]
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    obtain ⟨_, hs1eq⟩ := vec_index_eq_ok hs1
    rw [is_phase_waiting_eq] at h2; simp only [bind_ok] at h2
    by_cases hwait : decide (s1.phase = SessionPhase.Waiting) = true
    · rw [ite_true_of hwait] at h2
      by_cases hj0 : jid = 0#u64
      · rw [ite_true_of hj0] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      rw [ite_false_of hj0] at h2
      by_cases hjne : (s1.active_job != jid) = true
      · rw [ite_true_of hjne] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      rw [ite_false_of hjne] at h2
      obtain ⟨o1, _, h3⟩ := bind_eq_ok h2
      cases o1 with
      | none =>
        obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h3
        have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        exact stepSummary_close_at hwf hcl htgt trivial
      | some v =>
        dsimp only at h3
        by_cases htok_le : v > s1.token_budget
        · rw [ite_true_of htok_le] at h3
          obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h3
          have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
          exact stepSummary_close_at hwf hcl htgt trivial
        rw [ite_false_of htok_le] at h3
        obtain ⟨dinf, _, h4⟩ := bind_eq_ok h3
        obtain ⟨o2, _, h5⟩ := bind_eq_ok h4
        cases o2 with
        | none =>
          obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h5
          have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
          exact stepSummary_close_at hwf hcl htgt trivial
        | some v1 =>
          obtain ⟨⟨s2, back⟩, hmut, hret⟩ := bind_eq_ok h5
          obtain ⟨hi', hs2eq, hback⟩ := vec_index_mut_eq_ok hmut
          have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
          subst hs2eq; subst hback
          have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
          have hph : (st.sessions.val[idx.val]'hi').phase = SessionPhase.Waiting := by
            rw [← hs1eq]; simpa using hwait
          have htle : v.val ≤ (st.sessions.val[idx.val]'hi').token_budget.val := by
            rw [← hs1eq]; simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at htok_le; exact htok_le
          apply stepSummary_set_session hwf hi' (htgt hi')
          · simp [sessionImmutableEq]
          · exact fun _ => by simp [hph, isActivePhase]
          · exact htle
          · exact hold.2.2.2.2.2.2.2.1
          · exact fun hcl => by cases hcl
          · exact Nat.le_refl _
          · exact Nat.le_refl _
          · exact Nat.le_refl _
          · exact fun hcl => by rw [hph] at hcl; cases hcl
          · exact fun hst _ => by rw [hph] at hst; cases hst
          · exact fun hh _ => by rw [hph] at hh; cases hh
          · trivial
    · rw [ite_false_of hwait] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial

theorem turn_release_timer_summary {st st' : PolicyState} (hwf : WellFormed st)
    {sid now : Std.U64} {eff : PolicyEffect}
    (h : actions.turn_release_timer st sid now = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.TurnReleaseTimer sid now) eff := by
  unfold actions.turn_release_timer at h
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
  cases oi with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    have htgt : ∀ hi' : idx.val < st.sessions.val.length,
        eventTargetSession (PolicyEvent.TurnReleaseTimer sid now) =
          some (st.sessions.val[idx.val]'hi').session_id := fun _ => by simp [eventTargetSession, hsid]
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    obtain ⟨_, hs1eq⟩ := vec_index_eq_ok hs1
    have hfind_s1 : findSession st sid = some s1 := by
      rw [hs1eq, ← hsid]; exact findSession_eq_some_of_idx hwf hi
    rw [is_phase_holding_eq] at h2; simp only [bind_ok] at h2
    by_cases hhold_b : decide (s1.phase = SessionPhase.Holding) = true
    · rw [ite_true_of hhold_b] at h2
      by_cases hlt : now < s1.turn_release_ms
      · rw [ite_true_of hlt] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      rw [ite_false_of hlt] at h2
      have hrel : (st.sessions.val[idx.val]'hi).turn_release_ms.val ≤ now.val := by
        rw [← hs1eq]; simp only [UScalar.lt_equiv, not_lt] at hlt; exact hlt
      have hph : (st.sessions.val[idx.val]'hi).phase = SessionPhase.Holding := by
        rw [← hs1eq]; simpa using hhold_b
      cases hpt : s1.pending_terminal with
      | None =>
        rw [hpt] at h2; dsimp only at h2
        have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        exact stepSummary_noop hwf _ _ trivial
      | Reply =>
        rw [hpt] at h2; dsimp only at h2
        obtain ⟨⟨s2, back⟩, hmut, hret⟩ := bind_eq_ok h2
        obtain ⟨hi', hs2eq, hback⟩ := vec_index_mut_eq_ok hmut
        have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        subst hs2eq; subst hback
        have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
        apply stepSummary_set_session hwf hi' (htgt hi')
        · simp [sessionImmutableEq]
        · exact fun _ => by simp [hph, isActivePhase]
        · exact hold.2.2.2.2.2.2.1
        · exact hold.2.2.2.2.2.2.2.1
        · exact fun hcl => by cases hcl
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · exact fun hcl => by rw [hph] at hcl; cases hcl
        · exact fun hst _ => by rw [hph] at hst; cases hst
        · exact fun _ _ => ⟨now, by rw [hsid], hrel⟩
        · exact ⟨s1, hfind_s1, rfl⟩
      | Done =>
        rw [hpt] at h2; dsimp only at h2
        obtain ⟨⟨s2, back⟩, hmut, hret⟩ := bind_eq_ok h2
        obtain ⟨hi', hs2eq, hback⟩ := vec_index_mut_eq_ok hmut
        have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        subst hs2eq; subst hback
        have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
        apply stepSummary_set_session hwf hi' (htgt hi')
        · simp [sessionImmutableEq]
        · exact fun _ => by simp [hph, isActivePhase]
        · exact hold.2.2.2.2.2.2.1
        · exact hold.2.2.2.2.2.2.2.1
        · exact fun hcl => by cases hcl
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · exact fun hcl => by rw [hph] at hcl; cases hcl
        · exact fun hst _ => by rw [hph] at hst; cases hst
        · exact fun _ _ => ⟨now, by rw [hsid], hrel⟩
        · exact ⟨s1, hfind_s1, rfl⟩
      | Fault =>
        rw [hpt] at h2; dsimp only at h2
        obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h2
        have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        exact stepSummary_close_at hwf hcl htgt ⟨s1, hfind_s1, rfl⟩
    · rw [ite_false_of hhold_b] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial

theorem close_session_summary {st st' : PolicyState} (hwf : WellFormed st)
    {conn sid : Std.U64} {eff : PolicyEffect}
    (h : actions.close_session st conn sid = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.CloseSession conn sid) eff := by
  unfold actions.close_session at h
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
  cases oi with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    have htgt : ∀ hi' : idx.val < st.sessions.val.length,
        eventTargetSession (PolicyEvent.CloseSession conn sid) =
          some (st.sessions.val[idx.val]'hi').session_id := fun _ => by simp [eventTargetSession, hsid]
    obtain ⟨s1, _, h2⟩ := bind_eq_ok h1
    by_cases hown : (s1.owner_conn != conn) = true
    · rw [ite_true_of hown] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
    rw [ite_false_of hown] at h2
    rw [is_phase_closed_eq] at h2; simp only [bind_ok] at h2
    by_cases hcl_b : decide (s1.phase = SessionPhase.Closed) = true
    · rw [ite_true_of hcl_b] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
    rw [ite_false_of hcl_b] at h2
    obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h2
    have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    exact stepSummary_close_at hwf hcl htgt trivial

theorem force_close_session_summary {st st' : PolicyState} (hwf : WellFormed st)
    {sid : Std.U64} {eff : PolicyEffect}
    (h : actions.force_close_session st sid = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.ForceCloseSession sid) eff := by
  unfold actions.force_close_session at h
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
  cases oi with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    have htgt : ∀ hi' : idx.val < st.sessions.val.length,
        eventTargetSession (PolicyEvent.ForceCloseSession sid) =
          some (st.sessions.val[idx.val]'hi').session_id := fun _ => by simp [eventTargetSession, hsid]
    obtain ⟨s1, _, h2⟩ := bind_eq_ok h1
    rw [is_phase_closed_eq] at h2; simp only [bind_ok] at h2
    by_cases hcl_b : decide (s1.phase = SessionPhase.Closed) = true
    · rw [ite_true_of hcl_b] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
    rw [ite_false_of hcl_b] at h2
    obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h2
    have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    exact stepSummary_close_at hwf hcl htgt trivial

theorem step_summary {st st' : PolicyState} (hwf : WellFormed st)
    {ev : PolicyEvent} {eff : PolicyEffect}
    (h : PolicyState.step st ev = ok (eff, st')) :
    StepSummary st st' ev eff := by
  unfold PolicyState.step ops.step at h
  cases ev with
  | DeployWorker pid d art ram fuel => exact deploy_worker_summary hwf h
  | OpenSession conn pid d rcore rrate rram rtok now => exact open_session_summary hwf h
  | ExecutorInitDone sid fuel okFlag => exact executor_init_done_summary hwf h
  | OpenReleaseTimer sid now => exact open_release_timer_summary hwf h
  | ClientRequest conn sid now payload => exact client_request_summary hwf h
  | ExecutorAction sid inv now fuel act => exact executor_action_summary hwf h
  | InferComplete sid jid now tok okFlag resp => exact infer_complete_summary hwf h
  | TurnReleaseTimer sid now => exact turn_release_timer_summary hwf h
  | CloseSession conn sid => exact close_session_summary hwf h
  | ForceCloseSession sid => exact force_close_session_summary hwf h

end Proofs
