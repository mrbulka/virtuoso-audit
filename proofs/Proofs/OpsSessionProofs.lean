import Proofs.OpsProofs

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem executor_init_done_summary {st st' : PolicyState} (hwf : WellFormed st)
    {sid fuel : Std.U64} {okFlag : Bool} {eff : PolicyEffect}
    (h : ops.executor_init_done st sid fuel okFlag = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.ExecutorInitDone sid fuel okFlag) eff := by
  unfold ops.executor_init_done at h
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
  cases oi with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    have htgt : ∀ hi' : idx.val < st.sessions.val.length,
        eventTargetSession (PolicyEvent.ExecutorInitDone sid fuel okFlag) =
          some (st.sessions.val[idx.val]'hi').session_id := fun _ => by simp [eventTargetSession, hsid]
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    obtain ⟨_, hs1eq⟩ := vec_index_eq_ok hs1
    rw [is_phase_starting_eq] at h2; simp only [bind_ok] at h2
    by_cases hstart : decide (s1.phase = SessionPhase.Starting) = true
    · rw [ite_true_of hstart] at h2
      by_cases hinit : s1.init_done = true
      · rw [ite_true_of hinit] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      rw [ite_false_of hinit] at h2
      obtain ⟨ow, _, h3⟩ := bind_eq_ok h2
      cases ow with
      | none => have := Result.ok_injective h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      | some wi =>
        obtain ⟨we, _, h4⟩ := bind_eq_ok h3
        obtain ⟨o2, _, h5⟩ := bind_eq_ok h4
        cases o2 with
        | none =>
          obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h5
          have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
          exact stepSummary_close_at hwf hcl htgt trivial
        | some v =>
          obtain ⟨o3, _, h5b⟩ := bind_eq_ok h5
          cases o3 with
          | none =>
            obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h5b
            have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
            exact stepSummary_close_at hwf hcl htgt trivial
          | some v1 =>
            obtain ⟨o4, _, h6⟩ := bind_eq_ok h5b
            cases o4 with
            | none =>
              obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h6
              have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
              exact stepSummary_close_at hwf hcl htgt trivial
            | some v2 =>
              obtain ⟨o5, _, h6b⟩ := bind_eq_ok h6
              cases o5 with
              | none =>
                obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h6b
                have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
                exact stepSummary_close_at hwf hcl htgt trivial
              | some v3 =>
                obtain ⟨o6, _, h6c⟩ := bind_eq_ok h6b
                cases o6 with
                | none =>
                  obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h6c
                  have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
                  exact stepSummary_close_at hwf hcl htgt trivial
                | some v4 =>
                  obtain ⟨o7, _, h6d⟩ := bind_eq_ok h6c
                  cases o7 with
                  | none =>
                    obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h6d
                    have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
                    exact stepSummary_close_at hwf hcl htgt trivial
                  | some v5 =>
                    obtain ⟨⟨s3, back⟩, hmut, hret⟩ := bind_eq_ok h6d
                    obtain ⟨hi', hs3eq, hback⟩ := vec_index_mut_eq_ok hmut
                    have hret' := Result.ok_injective hret
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret'
                    subst hs3eq; subst hback
                    have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
                    have hph : (st.sessions.val[idx.val]'hi').phase = SessionPhase.Starting := by
                      rw [← hs1eq]; simpa using hstart
                    apply stepSummary_set_session hwf hi' (htgt hi')
                    · simp [sessionImmutableEq]
                    · exact fun h => h
                    · exact hold.2.2.2.2.2.2.1
                    · exact hold.2.2.2.2.2.2.2.1
                    · exact fun hcl => by rw [hph] at hcl; cases hcl
                    · exact Nat.le_refl _
                    · exact Nat.le_refl _
                    · exact Nat.le_refl _
                    · exact fun hcl => by rw [hph] at hcl; cases hcl
                    · exact fun _ hr => by rw [hph] at hr; cases hr
                    · exact fun hh _ => by rw [hph] at hh; cases hh
                    · trivial
    · rw [ite_false_of hstart] at h2
      have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial

theorem open_release_timer_summary {st st' : PolicyState} (hwf : WellFormed st)
    {sid now : Std.U64} {eff : PolicyEffect}
    (h : ops.open_release_timer st sid now = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.OpenReleaseTimer sid now) eff := by
  unfold ops.open_release_timer at h
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
  cases oi with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    have htgt : ∀ hi' : idx.val < st.sessions.val.length,
        eventTargetSession (PolicyEvent.OpenReleaseTimer sid now) =
          some (st.sessions.val[idx.val]'hi').session_id := fun _ => by simp [eventTargetSession, hsid]
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    obtain ⟨_, hs1eq⟩ := vec_index_eq_ok hs1
    have hfind_s1 : findSession st sid = some s1 := by
      rw [hs1eq, ← hsid]; exact findSession_eq_some_of_idx hwf hi
    rw [is_phase_starting_eq] at h2; simp only [bind_ok] at h2
    by_cases hstart : decide (s1.phase = SessionPhase.Starting) = true
    · rw [ite_true_of hstart] at h2
      by_cases hinit : s1.init_done = true
      · rw [ite_true_of hinit] at h2
        by_cases hlt : now < s1.open_release_ms
        · rw [ite_true_of hlt] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
        rw [ite_false_of hlt] at h2
        by_cases hfail : s1.open_failed = true
        · rw [ite_true_of hfail] at h2
          obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h2
          have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
          exact stepSummary_close_at hwf hcl htgt ⟨s1, hfind_s1, rfl⟩
        · rw [ite_false_of hfail] at h2
          obtain ⟨⟨s2, back⟩, hmut, hret⟩ := bind_eq_ok h2
          obtain ⟨hi', hs2eq, hback⟩ := vec_index_mut_eq_ok hmut
          have hret' := Result.ok_injective hret
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret'
          subst hs2eq; subst hback
          have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
          have hph : (st.sessions.val[idx.val]'hi').phase = SessionPhase.Starting := by
            rw [← hs1eq]; simpa using hstart
          have hrel : (st.sessions.val[idx.val]'hi').open_release_ms.val ≤ now.val := by
            rw [← hs1eq]; simp only [UScalar.lt_equiv, not_lt] at hlt; exact hlt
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
          · exact fun _ _ => ⟨now, by rw [hsid], by rw [← hs1eq]; exact hinit,
              by rw [← hs1eq]; exact Bool.eq_false_iff.mpr hfail, hrel⟩
          · exact fun hh _ => by rw [hph] at hh; cases hh
          · exact ⟨s1, hfind_s1, rfl⟩
      · rw [ite_false_of hinit] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
    · rw [ite_false_of hstart] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial

theorem client_request_summary {st st' : PolicyState} (hwf : WellFormed st)
    {conn sid now : Std.U64} {payload : alloc.vec.Vec Std.U8} {eff : PolicyEffect}
    (h : ops.client_request st conn sid now payload = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.ClientRequest conn sid now payload) eff := by
  unfold ops.client_request at h
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
  cases oi with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    have htgt : ∀ hi' : idx.val < st.sessions.val.length,
        eventTargetSession (PolicyEvent.ClientRequest conn sid now payload) =
          some (st.sessions.val[idx.val]'hi').session_id := fun _ => by simp [eventTargetSession, hsid]
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    obtain ⟨_, hs1eq⟩ := vec_index_eq_ok hs1
    have hfind_s1 : findSession st sid = some s1 := by
      rw [hs1eq, ← hsid]; exact findSession_eq_some_of_idx hwf hi
    by_cases hown : (s1.owner_conn != conn) = true
    · rw [ite_true_of hown] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
    · rw [ite_false_of hown] at h2
      have hown_eq : s1.owner_conn = conn := UScalar.eq_of_val_eq (by simpa using hown)
      cases hph : s1.phase with
      | Starting => rw [hph] at h2; dsimp only at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ ⟨s1, hfind_s1, hown_eq⟩
      | Running => rw [hph] at h2; dsimp only at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ ⟨s1, hfind_s1, hown_eq⟩
      | Waiting => rw [hph] at h2; dsimp only at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ ⟨s1, hfind_s1, hown_eq⟩
      | Holding => rw [hph] at h2; dsimp only at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ ⟨s1, hfind_s1, hown_eq⟩
      | Closed => rw [hph] at h2; dsimp only at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      | Ready =>
        rw [hph] at h2; dsimp only at h2
        by_cases hi0 : st.next_invocation_id = 0#u64
        · rw [ite_true_of hi0] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
        rw [ite_false_of hi0] at h2
        by_cases hinvmax : st.next_invocation_id = core.num.U64.MAX
        · rw [ite_true_of hinvmax] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
        rw [ite_false_of hinvmax] at h2
        obtain ⟨o1, _, h2b⟩ := bind_eq_ok h2
        cases o1 with
        | none => have := Result.ok_injective h2b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
        | some v =>
          obtain ⟨o2, _, h3⟩ := bind_eq_ok h2b
          cases o2 with
          | none => have := Result.ok_injective h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
          | some v1 =>
            obtain ⟨o3, _, h3b⟩ := bind_eq_ok h3
            cases o3 with
            | none => have := Result.ok_injective h3b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
            | some v2 =>
              obtain ⟨o4, _, h3c⟩ := bind_eq_ok h3b
              cases o4 with
              | none => have := Result.ok_injective h3c; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
              | some v3 =>
                obtain ⟨ninv, hninv, h4⟩ := bind_eq_ok h3c
                obtain ⟨⟨s2, back⟩, hmut, hret⟩ := bind_eq_ok h4
                obtain ⟨hi', hs2eq, hback⟩ := vec_index_mut_eq_ok hmut
                have hret' := Result.ok_injective hret
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret'
                subst hs2eq; subst hback
                have hninv_val := u64_add_one_eq_ok hinvmax hninv
                have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
                have hph' : (st.sessions.val[idx.val]'hi').phase = SessionPhase.Ready := by
                  rw [← hs1eq]; exact hph
                apply stepSummary_set_session hwf hi' (htgt hi')
                · simp [sessionImmutableEq]
                · exact fun _ => by simp [hph', isActivePhase]
                · exact hold.2.2.2.2.2.2.1
                · exact hold.2.2.2.2.2.2.2.1
                · exact fun hcl => by cases hcl
                · exact Nat.le_refl _
                · omega
                · exact Nat.le_refl _
                · exact fun hcl => by rw [hph'] at hcl; cases hcl
                · exact fun hst _ => by rw [hph'] at hst; cases hst
                · exact fun hh _ => by rw [hph'] at hh; cases hh
                · trivial

end Proofs
