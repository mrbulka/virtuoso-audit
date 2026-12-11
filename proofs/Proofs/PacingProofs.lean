import Proofs.SingleEventProofs

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem proof_invocation_consumed_on_release_or_close : Prop_InvocationConsumedOnReleaseOrClose := by
  intro st st1 st2 sid inv now1 now2 fuel act evClose eff1 eff2 hwf hev h1 hnotrej h2
  have hnr : ¬∃ r, eff1 = PolicyEffect.Rejected r := by rw [hnotrej]; exact id
  have hwf1 : WellFormed st1 := (step_summary hwf h1).1
  have hpost : ∃ s', findSession st1 sid = some s' ∧ s'.phase ≠ SessionPhase.Running := by
    rcases hev with rfl | rfl
    · change actions.turn_release_timer st sid now1 = ok (eff1, st1) at h1
      unfold actions.turn_release_timer at h1
      obtain ⟨oi, hoi, hb1⟩ := bind_eq_ok h1
      cases oi with
      | none => exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb1)).1.symm⟩).elim
      | some idx =>
        have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
        simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
        obtain ⟨hi, hsid, _⟩ := hidx
        obtain ⟨s1, _, hb2⟩ := bind_eq_ok hb1
        rw [is_phase_holding_eq] at hb2; simp only [bind_ok] at hb2
        by_cases hh : decide (s1.phase = SessionPhase.Holding) = true
        · rw [ite_true_of hh] at hb2
          by_cases hlt : now1 < s1.turn_release_ms
          · rw [ite_true_of hlt] at hb2; exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb2)).1.symm⟩).elim
          rw [ite_false_of hlt] at hb2
          cases hpt : s1.pending_terminal with
          | None => rw [hpt] at hb2; dsimp only at hb2; exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb2)).1.symm⟩).elim
          | Reply =>
            rw [hpt] at hb2; dsimp only at hb2
            obtain ⟨⟨s2, back⟩, hmut, hr⟩ := bind_eq_ok hb2
            obtain ⟨hi', hs2eq, hback⟩ := vec_index_mut_eq_ok hmut
            have hst1 := (Prod.mk.inj (Result.ok_injective hr)).2
            subst hst1; subst hs2eq; subst hback
            exact ⟨_, by rw [← hsid]; apply findSession_set_eq hwf hi'; rfl, by intro hc; cases hc⟩
          | Done =>
            rw [hpt] at hb2; dsimp only at hb2
            obtain ⟨⟨s2, back⟩, hmut, hr⟩ := bind_eq_ok hb2
            obtain ⟨hi', hs2eq, hback⟩ := vec_index_mut_eq_ok hmut
            have hst1 := (Prod.mk.inj (Result.ok_injective hr)).2
            subst hst1; subst hs2eq; subst hback
            exact ⟨_, by rw [← hsid]; apply findSession_set_eq hwf hi'; rfl, by intro hc; cases hc⟩
          | Fault =>
            rw [hpt] at hb2; dsimp only at hb2
            obtain ⟨stx, hcl, hr⟩ := bind_eq_ok hb2
            have hst1 := (Prod.mk.inj (Result.ok_injective hr)).2; subst hst1
            obtain ⟨hi', rfl⟩ := close_at_eq_ok hcl
            exact ⟨closedSession (st.sessions.val[idx.val]'hi'),
              by rw [← hsid]; apply findSession_set_eq hwf hi'; rfl, by simp [closedSession]⟩
        · rw [ite_false_of hh] at hb2; exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb2)).1.symm⟩).elim
    · change actions.force_close_session st sid = ok (eff1, st1) at h1
      unfold actions.force_close_session at h1
      obtain ⟨oi, hoi, hb1⟩ := bind_eq_ok h1
      cases oi with
      | none => exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb1)).1.symm⟩).elim
      | some idx =>
        have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
        simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
        obtain ⟨hi, hsid, _⟩ := hidx
        obtain ⟨s1, _, hb2⟩ := bind_eq_ok hb1
        rw [is_phase_closed_eq] at hb2; simp only [bind_ok] at hb2
        by_cases hcl : decide (s1.phase = SessionPhase.Closed) = true
        · rw [ite_true_of hcl] at hb2; exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb2)).1.symm⟩).elim
        rw [ite_false_of hcl] at hb2
        obtain ⟨stx, hcl2, hr⟩ := bind_eq_ok hb2
        have hst1 := (Prod.mk.inj (Result.ok_injective hr)).2; subst hst1
        obtain ⟨hi', rfl⟩ := close_at_eq_ok hcl2
        exact ⟨closedSession (st.sessions.val[idx.val]'hi'),
          by rw [← hsid]; apply findSession_set_eq hwf hi'; rfl, by simp [closedSession]⟩
  obtain ⟨s', hfind', hne⟩ := hpost
  obtain ⟨idx2, hi2, hidx2, hseq2⟩ := find_session_idx_of_findSession hwf1 hfind'
  change actions.executor_action st1 sid inv now2 fuel act = ok (eff2, st2) at h2
  unfold actions.executor_action at h2
  dsimp only at h2
  rw [hidx2] at h2; simp only [bind_ok] at h2
  have hget2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Session) st1.sessions idx2 = ok s' := by
    rw [alloc.vec.Vec.index_slice_index, ← hseq2]
    obtain ⟨x, hx, hxeq⟩ := spec_exists_ok (alloc.vec.Vec.index_usize_spec st1.sessions idx2 hi2)
    rwa [hxeq] at hx
  rw [hget2] at h2; simp only [bind_ok, is_phase_running_eq] at h2
  have hfalse : ¬(decide (s'.phase = SessionPhase.Running) = true) := by simpa using hne
  rw [ite_false_of hfalse] at h2
  exact ⟨RejectReason.InvalidPhase, (Prod.mk.inj (Result.ok_injective h2)).1.symm⟩

theorem apply_fault_pacing {st st' : PolicyState} (hwf : WellFormed st)
    {idx : Std.Usize} {sid relMs : Std.U64} {s s' : Session}
    (hfind : findSession st sid = some s)
    (hsid : ∀ hi : idx.val < st.sessions.val.length, (st.sessions.val[idx.val]'hi).session_id = sid)
    (h : actions.apply_fault st idx sid = ok (PolicyEffect.ScheduleTurnRelease sid relMs, st'))
    (hfind' : findSession st' sid = some s') :
    s'.phase = SessionPhase.Holding ∧ s'.turn_release_ms = relMs ∧
    s.turn_start_ms.val + s.infer_wait_total_ms.val + st.cfg.turn_base_ms.val ≤ relMs.val := by
  unfold actions.apply_fault at h
  obtain ⟨sx, hsx, h1⟩ := bind_eq_ok h
  obtain ⟨hi, hsxeq⟩ := vec_index_eq_ok hsx
  have hsx_s : sx = s := by rw [hsxeq]; exact findSession_idx_unique hwf hfind hi (hsid hi)
  obtain ⟨o, _, h2⟩ := bind_eq_ok h1
  cases o with
  | none => obtain ⟨_, _, hr⟩ := bind_eq_ok h2; cases (Prod.mk.inj (Result.ok_injective hr)).1
  | some v =>
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2; have ho1_eq := lift_eq_ok ho1
    cases hc1 : o1 with
    | none => rw [hc1] at h3; dsimp only at h3; obtain ⟨_, _, hr⟩ := bind_eq_ok h3; cases (Prod.mk.inj (Result.ok_injective hr)).1
    | some v1 =>
      rw [hc1] at h3 ho1_eq; dsimp only at h3
      obtain ⟨o2, ho2, h4⟩ := bind_eq_ok h3; have ho2_eq := lift_eq_ok ho2
      cases hc2 : o2 with
      | none => rw [hc2] at h4; dsimp only at h4; obtain ⟨_, _, hr⟩ := bind_eq_ok h4; cases (Prod.mk.inj (Result.ok_injective hr)).1
      | some v2 =>
        rw [hc2] at h4 ho2_eq; dsimp only at h4
        obtain ⟨o3, ho3, h5⟩ := bind_eq_ok h4; have ho3_eq := lift_eq_ok ho3
        cases hc3 : o3 with
        | none => rw [hc3] at h5; dsimp only at h5; obtain ⟨_, _, hr⟩ := bind_eq_ok h5; cases (Prod.mk.inj (Result.ok_injective hr)).1
        | some v3 =>
          rw [hc3] at h5 ho3_eq; dsimp only at h5
          obtain ⟨⟨s1, back⟩, hmut, hr⟩ := bind_eq_ok h5
          obtain ⟨hi', hs1eq, hback⟩ := vec_index_mut_eq_ok hmut
          have hpair := Prod.mk.inj (Result.ok_injective hr)
          have hrel : v3 = relMs := by injection hpair.1
          have hst' := hpair.2; subst hrel; subst hst'; subst hs1eq; subst hback
          have hfeq := findSession_set_eq hwf hi' (s' := { st.sessions.val[idx.val]'hi' with
            phase := SessionPhase.Holding, turn_release_ms := v3,
            pending_terminal := TerminalKind.Fault, pending_reply := alloc.vec.Vec.new Std.U8 })
            rfl st.next_session_id st.next_invocation_id st.next_job_id
          rw [hsid hi', hfind'] at hfeq
          have hs'eq := Option.some.inj hfeq; subst hs'eq
          have hv1 := checked_add_u64_some ho1_eq.symm
          have hv2 := checked_add_u64_some ho2_eq.symm
          have hv3 := checked_add_u64_some ho3_eq.symm
          rw [hsx_s] at hv1; exact ⟨rfl, rfl, by omega⟩

theorem apply_terminal_pacing {st st' : PolicyState} (hwf : WellFormed st)
    {idx : Std.Usize} {sid fuel relMs : Std.U64} {kind : TerminalKind}
    {reply : alloc.vec.Vec Std.U8} {s s' : Session}
    (hfind : findSession st sid = some s)
    (hsid : ∀ hi : idx.val < st.sessions.val.length, (st.sessions.val[idx.val]'hi).session_id = sid)
    (h : actions.apply_terminal st idx sid kind reply fuel =
      ok (PolicyEffect.ScheduleTurnRelease sid relMs, st'))
    (hfind' : findSession st' sid = some s') :
    s'.phase = SessionPhase.Holding ∧ s'.turn_release_ms = relMs ∧
    s.turn_start_ms.val + s.infer_wait_total_ms.val + st.cfg.turn_base_ms.val ≤ relMs.val := by
  unfold actions.apply_terminal at h
  obtain ⟨sx, hsx, h1⟩ := bind_eq_ok h
  obtain ⟨hi, hsxeq⟩ := vec_index_eq_ok hsx
  have hsx_s : sx = s := by rw [hsxeq]; exact findSession_idx_unique hwf hfind hi (hsid hi)
  obtain ⟨o, _, h2⟩ := bind_eq_ok h1
  cases o with
  | none => exact apply_fault_pacing hwf hfind hsid h2 hfind'
  | some v =>
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2; have ho1_eq := lift_eq_ok ho1
    cases hc1 : o1 with
    | none => rw [hc1] at h3; dsimp only at h3; exact apply_fault_pacing hwf hfind hsid h3 hfind'
    | some v1 =>
      rw [hc1] at h3 ho1_eq; dsimp only at h3
      obtain ⟨o2, ho2, h4⟩ := bind_eq_ok h3; have ho2_eq := lift_eq_ok ho2
      cases hc2 : o2 with
      | none => rw [hc2] at h4; dsimp only at h4; exact apply_fault_pacing hwf hfind hsid h4 hfind'
      | some v2 =>
        rw [hc2] at h4 ho2_eq; dsimp only at h4
        obtain ⟨o3, ho3, h5⟩ := bind_eq_ok h4; have ho3_eq := lift_eq_ok ho3
        cases hc3 : o3 with
        | none => rw [hc3] at h5; dsimp only at h5; exact apply_fault_pacing hwf hfind hsid h5 hfind'
        | some v3 =>
          rw [hc3] at h5 ho3_eq; dsimp only at h5
          obtain ⟨⟨s1, back⟩, hmut, hr⟩ := bind_eq_ok h5
          obtain ⟨hi', hs1eq, hback⟩ := vec_index_mut_eq_ok hmut
          have hpair := Prod.mk.inj (Result.ok_injective hr)
          have hrel : v3 = relMs := by injection hpair.1
          have hst' := hpair.2; subst hrel; subst hst'; subst hs1eq; subst hback
          have hfeq := findSession_set_eq hwf hi' (s' := { st.sessions.val[idx.val]'hi' with
            phase := SessionPhase.Holding, turn_fuel := fuel, turn_release_ms := v3,
            pending_terminal := kind, pending_reply := reply })
            rfl st.next_session_id st.next_invocation_id st.next_job_id
          rw [hsid hi', hfind'] at hfeq
          have hs'eq := Option.some.inj hfeq; subst hs'eq
          have hv1 := checked_add_u64_some ho1_eq.symm
          have hv2 := checked_add_u64_some ho2_eq.symm
          have hv3 := checked_add_u64_some ho3_eq.symm
          rw [hsx_s] at hv1; exact ⟨rfl, rfl, by omega⟩

theorem proof_turn_release_pacing_bound : Prop_TurnReleasePacingBound := by
  intro st st' sid inv now fuel relMs act s s' hwf hfind hstep hfind'
  change actions.executor_action st sid inv now fuel act =
    ok (PolicyEffect.ScheduleTurnRelease sid relMs, st') at hstep
  unfold actions.executor_action at hstep
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok hstep
  cases oi with
  | none => cases (Prod.mk.inj (Result.ok_injective h1)).1
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid0, _⟩ := hidx
    have hsid : ∀ hi' : idx.val < st.sessions.val.length, (st.sessions.val[idx.val]'hi').session_id = sid :=
      fun _ => hsid0
    obtain ⟨s1, _, h2⟩ := bind_eq_ok h1
    rw [is_phase_running_eq] at h2; simp only [bind_ok] at h2
    by_cases hrun : decide (s1.phase = SessionPhase.Running) = true
    · rw [ite_true_of hrun] at h2
      by_cases hinv0 : inv = 0#u64
      · rw [ite_true_of hinv0] at h2; cases (Prod.mk.inj (Result.ok_injective h2)).1
      rw [ite_false_of hinv0] at h2
      by_cases hinvne : (s1.active_invocation != inv) = true
      · rw [ite_true_of hinvne] at h2; cases (Prod.mk.inj (Result.ok_injective h2)).1
      rw [ite_false_of hinvne] at h2
      obtain ⟨ow, _, h3⟩ := bind_eq_ok h2
      cases ow with
      | none => cases (Prod.mk.inj (Result.ok_injective h3)).1
      | some _ =>
        obtain ⟨we, _, h4⟩ := bind_eq_ok h3
        obtain ⟨o2, _, h5⟩ := bind_eq_ok h4
        cases o2 with
        | none => exact apply_fault_pacing hwf hfind hsid h5 hfind'
        | some _ =>
          obtain ⟨o3, _, h6⟩ := bind_eq_ok h5
          cases o3 with
          | none => exact apply_fault_pacing hwf hfind hsid h6 hfind'
          | some v1 =>
            dsimp only at h6
            by_cases hmf : v1 > we.max_turn_fuel
            · rw [ite_true_of hmf] at h6; exact apply_fault_pacing hwf hfind hsid h6 hfind'
            rw [ite_false_of hmf] at h6
            obtain ⟨o4, _, h7⟩ := bind_eq_ok h6
            cases o4 with
            | none => exact apply_fault_pacing hwf hfind hsid h7 hfind'
            | some _ =>
              cases act with
              | Yielded =>
                obtain ⟨o5, _, h8⟩ := bind_eq_ok h7
                cases o5 with
                | none => exact apply_fault_pacing hwf hfind hsid h8 hfind'
                | some _ =>
                  obtain ⟨o6, _, h9⟩ := bind_eq_ok h8
                  cases o6 with
                  | none => exact apply_fault_pacing hwf hfind hsid h9 hfind'
                  | some _ =>
                    obtain ⟨o7, _, h10⟩ := bind_eq_ok h9
                    cases o7 with
                    | none => exact apply_fault_pacing hwf hfind hsid h10 hfind'
                    | some _ =>
                      obtain ⟨o8, _, h11⟩ := bind_eq_ok h10
                      cases o8 with
                      | none => exact apply_fault_pacing hwf hfind hsid h11 hfind'
                      | some _ =>
                        obtain ⟨o9, _, h12⟩ := bind_eq_ok h11
                        cases o9 with
                        | none => exact apply_fault_pacing hwf hfind hsid h12 hfind'
                        | some _ =>
                          obtain ⟨⟨_, _⟩, _, hr⟩ := bind_eq_ok h12
                          cases (Prod.mk.inj (Result.ok_injective hr)).1
              | GetState =>
                obtain ⟨⟨_, _⟩, _, h8⟩ := bind_eq_ok h7
                obtain ⟨_, _, hr⟩ := bind_eq_ok h8
                cases (Prod.mk.inj (Result.ok_injective hr)).1
              | PutState bytes =>
                obtain ⟨i3, hi3, h8⟩ := bind_eq_ok h7
                have hi3_eq := lift_eq_ok hi3; subst hi3_eq
                by_cases hb : alloc.vec.Vec.len bytes > UScalar.cast .Usize st.cfg.max_state_bytes
                · rw [ite_true_of hb] at h8; exact apply_fault_pacing hwf hfind hsid h8 hfind'
                rw [ite_false_of hb] at h8
                obtain ⟨⟨_, _⟩, _, hr⟩ := bind_eq_ok h8
                cases (Prod.mk.inj (Result.ok_injective hr)).1
              | Infer ep0 m0 _ _ =>
                dsimp only at h7
                by_cases hep : ep0 > st.cfg.max_allowed_endpoint_id
                · rw [ite_true_of hep] at h7; exact apply_fault_pacing hwf hfind hsid h7 hfind'
                rw [ite_false_of hep] at h7
                by_cases hmod : m0 > st.cfg.max_allowed_model_id
                · rw [ite_true_of hmod] at h7; exact apply_fault_pacing hwf hfind hsid h7 hfind'
                rw [ite_false_of hmod] at h7
                obtain ⟨o5, _, h8⟩ := bind_eq_ok h7
                cases o5 with
                | none => exact apply_fault_pacing hwf hfind hsid h8 hfind'
                | some v3 =>
                  dsimp only at h8
                  by_cases htb : v3 > s1.token_budget
                  · rw [ite_true_of htb] at h8; exact apply_fault_pacing hwf hfind hsid h8 hfind'
                  rw [ite_false_of htb] at h8
                  by_cases hj0 : st.next_job_id = 0#u64
                  · rw [ite_true_of hj0] at h8; exact apply_fault_pacing hwf hfind hsid h8 hfind'
                  rw [ite_false_of hj0] at h8
                  by_cases hjm : st.next_job_id = core.num.U64.MAX
                  · rw [ite_true_of hjm] at h8; exact apply_fault_pacing hwf hfind hsid h8 hfind'
                  rw [ite_false_of hjm] at h8
                  obtain ⟨_, _, h9⟩ := bind_eq_ok h8
                  obtain ⟨⟨_, _⟩, _, hr⟩ := bind_eq_ok h9
                  cases (Prod.mk.inj (Result.ok_injective hr)).1
              | Reply _ => exact apply_terminal_pacing hwf hfind hsid h7 hfind'
              | Done => exact apply_terminal_pacing hwf hfind hsid h7 hfind'
              | Trap => exact apply_fault_pacing hwf hfind hsid h7 hfind'
    · rw [ite_false_of hrun] at h2; cases (Prod.mk.inj (Result.ok_injective h2)).1

end Proofs
