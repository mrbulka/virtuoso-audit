import Proofs.OpsSessionProofs

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem apply_fault_summary {st st' : PolicyState} (hwf : WellFormed st)
    {ev : PolicyEvent} {idx : Std.Usize} {sid : Std.U64} {eff : PolicyEffect}
    (htgt : ∀ hi : idx.val < st.sessions.val.length,
      eventTargetSession ev = some (st.sessions.val[idx.val]'hi).session_id)
    (hph : ∀ hi : idx.val < st.sessions.val.length,
      (st.sessions.val[idx.val]'hi).phase = SessionPhase.Running)
    (h : actions.apply_fault st idx sid = ok (eff, st')) :
    StepSummary st st' ev eff := by
  unfold actions.apply_fault at h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  obtain ⟨o, _, h2⟩ := bind_eq_ok h1
  cases o with
  | none =>
    obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h2; have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_close_at hwf hcl htgt trivial
  | some v =>
    obtain ⟨o1, _, h3⟩ := bind_eq_ok h2
    cases o1 with
    | none =>
      obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h3; have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_close_at hwf hcl htgt trivial
    | some v1 =>
      obtain ⟨o2, _, h4⟩ := bind_eq_ok h3
      cases o2 with
      | none =>
        obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h4; have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_close_at hwf hcl htgt trivial
      | some v2 =>
        obtain ⟨o3, _, h5⟩ := bind_eq_ok h4
        cases o3 with
        | none =>
          obtain ⟨st1, hcl, hret⟩ := bind_eq_ok h5; have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_close_at hwf hcl htgt trivial
        | some v3 =>
          obtain ⟨⟨s1, back⟩, hmut, hret⟩ := bind_eq_ok h5
          obtain ⟨hi, hs1eq, hback⟩ := vec_index_mut_eq_ok hmut
          have hret' := Result.ok_injective hret
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret'
          subst hs1eq; subst hback
          have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi) (List.getElem_mem hi)
          have hrun := hph hi
          apply stepSummary_set_session hwf hi (htgt hi)
          · simp [sessionImmutableEq]
          · exact fun _ => by simp [hrun, isActivePhase]
          · exact hold.2.2.2.2.2.2.1
          · exact hold.2.2.2.2.2.2.2.1
          · exact fun hcl => by cases hcl
          · exact Nat.le_refl _
          · exact Nat.le_refl _
          · exact Nat.le_refl _
          · exact fun hcl => by rw [hrun] at hcl; cases hcl
          · exact fun _ hr => by cases hr
          · exact fun _ hr => by cases hr
          · trivial

theorem apply_terminal_summary {st st' : PolicyState} (hwf : WellFormed st)
    {ev : PolicyEvent} {idx : Std.Usize} {sid fuel : Std.U64}
    {kind : TerminalKind} {reply : alloc.vec.Vec Std.U8} {eff : PolicyEffect}
    (htgt : ∀ hi : idx.val < st.sessions.val.length,
      eventTargetSession ev = some (st.sessions.val[idx.val]'hi).session_id)
    (hph : ∀ hi : idx.val < st.sessions.val.length,
      (st.sessions.val[idx.val]'hi).phase = SessionPhase.Running)
    (h : actions.apply_terminal st idx sid kind reply fuel = ok (eff, st')) :
    StepSummary st st' ev eff := by
  unfold actions.apply_terminal at h
  obtain ⟨s, _, h1⟩ := bind_eq_ok h
  obtain ⟨o, _, h2⟩ := bind_eq_ok h1
  cases o with
  | none => exact apply_fault_summary hwf htgt hph h2
  | some v =>
    obtain ⟨o1, _, h3⟩ := bind_eq_ok h2
    cases o1 with
    | none => exact apply_fault_summary hwf htgt hph h3
    | some v1 =>
      obtain ⟨o2, _, h4⟩ := bind_eq_ok h3
      cases o2 with
      | none => exact apply_fault_summary hwf htgt hph h4
      | some v2 =>
        obtain ⟨o3, _, h5⟩ := bind_eq_ok h4
        cases o3 with
        | none => exact apply_fault_summary hwf htgt hph h5
        | some v3 =>
          obtain ⟨⟨s1, back⟩, hmut, hret⟩ := bind_eq_ok h5
          obtain ⟨hi, hs1eq, hback⟩ := vec_index_mut_eq_ok hmut
          have hret' := Result.ok_injective hret
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret'
          subst hs1eq; subst hback
          have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi) (List.getElem_mem hi)
          have hrun := hph hi
          apply stepSummary_set_session hwf hi (htgt hi)
          · simp [sessionImmutableEq]
          · exact fun _ => by simp [hrun, isActivePhase]
          · exact hold.2.2.2.2.2.2.1
          · exact hold.2.2.2.2.2.2.2.1
          · exact fun hcl => by cases hcl
          · exact Nat.le_refl _
          · exact Nat.le_refl _
          · exact Nat.le_refl _
          · exact fun hcl => by rw [hrun] at hcl; cases hcl
          · exact fun _ hr => by cases hr
          · exact fun _ hr => by cases hr
          · trivial

theorem executor_action_summary {st st' : PolicyState} (hwf : WellFormed st)
    {sid inv now fuel : Std.U64} {act : UntrustedAction} {eff : PolicyEffect}
    (h : actions.executor_action st sid inv now fuel act = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.ExecutorAction sid inv now fuel act) eff := by
  unfold actions.executor_action at h
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
  cases oi with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    have htgt : ∀ hi' : idx.val < st.sessions.val.length,
        eventTargetSession (PolicyEvent.ExecutorAction sid inv now fuel act) =
          some (st.sessions.val[idx.val]'hi').session_id := fun _ => by simp [eventTargetSession, hsid]
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    obtain ⟨_, hs1eq⟩ := vec_index_eq_ok hs1
    rw [is_phase_running_eq] at h2; simp only [bind_ok] at h2
    by_cases hrun_b : decide (s1.phase = SessionPhase.Running) = true
    · rw [ite_true_of hrun_b] at h2
      have hrun : ∀ hi' : idx.val < st.sessions.val.length,
          (st.sessions.val[idx.val]'hi').phase = SessionPhase.Running := fun _ => by
        rw [← hs1eq]; simpa using hrun_b
      by_cases hinv0 : inv = 0#u64
      · rw [ite_true_of hinv0] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      rw [ite_false_of hinv0] at h2
      by_cases hinvne : (s1.active_invocation != inv) = true
      · rw [ite_true_of hinvne] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      rw [ite_false_of hinvne] at h2
      obtain ⟨ow, _, h3⟩ := bind_eq_ok h2
      cases ow with
      | none => have := Result.ok_injective h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      | some wi =>
        obtain ⟨we, _, h4⟩ := bind_eq_ok h3
        obtain ⟨o2, _, h5⟩ := bind_eq_ok h4
        cases o2 with
        | none => exact apply_fault_summary hwf htgt hrun h5
        | some v =>
          obtain ⟨o3, _, h6⟩ := bind_eq_ok h5
          cases o3 with
          | none => exact apply_fault_summary hwf htgt hrun h6
          | some v1 =>
            dsimp only at h6
            by_cases hmaxf : v1 > we.max_turn_fuel
            · rw [ite_true_of hmaxf] at h6; exact apply_fault_summary hwf htgt hrun h6
            rw [ite_false_of hmaxf] at h6
            obtain ⟨o4, _, h7⟩ := bind_eq_ok h6
            cases o4 with
            | none => exact apply_fault_summary hwf htgt hrun h7
            | some v2 =>
              cases act with
              | Yielded =>
                obtain ⟨o5, _, h8⟩ := bind_eq_ok h7
                cases o5 with
                | none => exact apply_fault_summary hwf htgt hrun h8
                | some v3 =>
                  obtain ⟨o6, _, h9⟩ := bind_eq_ok h8
                  cases o6 with
                  | none => exact apply_fault_summary hwf htgt hrun h9
                  | some v4 =>
                    obtain ⟨o7, _, h10⟩ := bind_eq_ok h9
                    cases o7 with
                    | none => exact apply_fault_summary hwf htgt hrun h10
                    | some v5 =>
                      obtain ⟨o8, _, h11⟩ := bind_eq_ok h10
                      cases o8 with
                      | none => exact apply_fault_summary hwf htgt hrun h11
                      | some v6 =>
                        obtain ⟨o9, _, h12⟩ := bind_eq_ok h11
                        cases o9 with
                        | none => exact apply_fault_summary hwf htgt hrun h12
                        | some v7 =>
                          obtain ⟨⟨s3, back⟩, hmut, hret⟩ := bind_eq_ok h12
                          obtain ⟨hi', hs3eq, hback⟩ := vec_index_mut_eq_ok hmut
                          have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
                          subst hs3eq; subst hback
                          have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
                          have hr := hrun hi'
                          apply stepSummary_set_session hwf hi' (htgt hi')
                          · simp [sessionImmutableEq]
                          · exact fun x => x
                          · exact hold.2.2.2.2.2.2.1
                          · exact hold.2.2.2.2.2.2.2.1
                          · exact fun hcl => by rw [hr] at hcl; cases hcl
                          · exact Nat.le_refl _
                          · exact Nat.le_refl _
                          · exact Nat.le_refl _
                          · exact fun hcl => by rw [hr] at hcl; cases hcl
                          · exact fun hst _ => by rw [hr] at hst; cases hst
                          · exact fun hh _ => by rw [hr] at hh; cases hh
                          · trivial
              | GetState =>
                obtain ⟨⟨s3, back⟩, hmut, h8⟩ := bind_eq_ok h7
                obtain ⟨hi', hs3eq, hback⟩ := vec_index_mut_eq_ok hmut
                obtain ⟨state, _, hret⟩ := bind_eq_ok h8
                have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
                subst hs3eq; subst hback
                have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
                have hr := hrun hi'
                apply stepSummary_set_session hwf hi' (htgt hi')
                · simp [sessionImmutableEq]
                · exact fun x => x
                · exact hold.2.2.2.2.2.2.1
                · exact hold.2.2.2.2.2.2.2.1
                · exact fun hcl => by rw [hr] at hcl; cases hcl
                · exact Nat.le_refl _
                · exact Nat.le_refl _
                · exact Nat.le_refl _
                · exact fun hcl => by rw [hr] at hcl; cases hcl
                · exact fun hst _ => by rw [hr] at hst; cases hst
                · exact fun hh _ => by rw [hr] at hh; cases hh
                · trivial
              | PutState bytes =>
                obtain ⟨i3, hi3, h8⟩ := bind_eq_ok h7
                have hi3_eq := lift_eq_ok hi3; subst hi3_eq
                by_cases hbytes : alloc.vec.Vec.len bytes > UScalar.cast .Usize st.cfg.max_state_bytes
                · rw [ite_true_of hbytes] at h8; exact apply_fault_summary hwf htgt hrun h8
                rw [ite_false_of hbytes] at h8
                have hblen : bytes.val.length ≤ st.cfg.max_state_bytes.val := by
                  simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length,
                    u32_cast_usize_val, not_lt] at hbytes
                  exact hbytes
                obtain ⟨⟨s3, back⟩, hmut, hret⟩ := bind_eq_ok h8
                obtain ⟨hi', hs3eq, hback⟩ := vec_index_mut_eq_ok hmut
                have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
                subst hs3eq; subst hback
                have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
                have hr := hrun hi'
                apply stepSummary_set_session hwf hi' (htgt hi')
                · simp [sessionImmutableEq]
                · exact fun x => x
                · exact hold.2.2.2.2.2.2.1
                · exact hblen
                · exact fun hcl => by rw [hr] at hcl; cases hcl
                · exact Nat.le_refl _
                · exact Nat.le_refl _
                · exact Nat.le_refl _
                · exact fun hcl => by rw [hr] at hcl; cases hcl
                · exact fun hst _ => by rw [hr] at hst; cases hst
                · exact fun hh _ => by rw [hr] at hh; cases hh
                · trivial
              | Infer ep model maxTok prompt =>
                dsimp only at h7
                by_cases hep : ep > st.cfg.max_allowed_endpoint_id
                · rw [ite_true_of hep] at h7; exact apply_fault_summary hwf htgt hrun h7
                rw [ite_false_of hep] at h7
                by_cases hmod : model > st.cfg.max_allowed_model_id
                · rw [ite_true_of hmod] at h7; exact apply_fault_summary hwf htgt hrun h7
                rw [ite_false_of hmod] at h7
                obtain ⟨o5, _, h8⟩ := bind_eq_ok h7
                cases o5 with
                | none => exact apply_fault_summary hwf htgt hrun h8
                | some v3 =>
                  dsimp only at h8
                  by_cases htb : v3 > s1.token_budget
                  · rw [ite_true_of htb] at h8; exact apply_fault_summary hwf htgt hrun h8
                  rw [ite_false_of htb] at h8
                  by_cases hj0 : st.next_job_id = 0#u64
                  · rw [ite_true_of hj0] at h8; exact apply_fault_summary hwf htgt hrun h8
                  rw [ite_false_of hj0] at h8
                  by_cases hjobmax : st.next_job_id = core.num.U64.MAX
                  · rw [ite_true_of hjobmax] at h8; exact apply_fault_summary hwf htgt hrun h8
                  rw [ite_false_of hjobmax] at h8
                  obtain ⟨njid, hnjid, h9⟩ := bind_eq_ok h8
                  obtain ⟨⟨s3, back⟩, hmut, hret⟩ := bind_eq_ok h9
                  obtain ⟨hi', hs3eq, hback⟩ := vec_index_mut_eq_ok hmut
                  have := Result.ok_injective hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
                  subst hs3eq; subst hback
                  have hnjid_val := u64_add_one_eq_ok hjobmax hnjid
                  have hold := hwf.2.2.2.2.2.2.2.2.2.1 (st.sessions.val[idx.val]'hi') (List.getElem_mem hi')
                  have hr := hrun hi'
                  apply stepSummary_set_session hwf hi' (htgt hi')
                  · simp [sessionImmutableEq]
                  · exact fun _ => by simp [hr, isActivePhase]
                  · exact hold.2.2.2.2.2.2.1
                  · exact hold.2.2.2.2.2.2.2.1
                  · exact fun hcl => by cases hcl
                  · exact Nat.le_refl _
                  · exact Nat.le_refl _
                  · omega
                  · exact fun hcl => by rw [hr] at hcl; cases hcl
                  · exact fun hst _ => by rw [hr] at hst; cases hst
                  · exact fun hh _ => by rw [hr] at hh; cases hh
                  · trivial
              | Reply bytes => exact apply_terminal_summary hwf htgt hrun h7
              | Done => exact apply_terminal_summary hwf htgt hrun h7
              | Trap => exact apply_fault_summary hwf htgt hrun h7
    · rw [ite_false_of hrun_b] at h2
      have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial

end Proofs
