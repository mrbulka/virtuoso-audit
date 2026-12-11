import Proofs.ActionsRestProofs

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem proof_client_request_requires_owner : Prop_ClientRequestRequiresOwner := by
  intro st st' conn sid now payload eff s hwf hfind hne hstep
  obtain ⟨idx, hi, hidx, hseq⟩ := find_session_idx_of_findSession hwf hfind
  change ops.client_request st conn sid now payload = ok (eff, st') at hstep
  unfold ops.client_request at hstep
  dsimp only at hstep
  rw [hidx] at hstep; simp only [bind_ok] at hstep
  have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Session) st.sessions idx = ok s := by
    rw [alloc.vec.Vec.index_slice_index, ← hseq]
    obtain ⟨x, hx, hxeq⟩ := spec_exists_ok (alloc.vec.Vec.index_usize_spec st.sessions idx hi)
    rwa [hxeq] at hx
  rw [hget] at hstep; simp only [bind_ok] at hstep
  have hneq : (s.owner_conn != conn) = true := bne_iff_ne.mpr hne
  rw [ite_true_of hneq] at hstep
  exact Prod.mk.inj (Result.ok_injective hstep.symm)

theorem proof_premature_request_during_holding_is_busy : Prop_PrematureRequestDuringHoldingIsBusy := by
  intro st st' conn sid now payload eff s hwf hfind hown hph hstep
  obtain ⟨idx, hi, hidx, hseq⟩ := find_session_idx_of_findSession hwf hfind
  change ops.client_request st conn sid now payload = ok (eff, st') at hstep
  unfold ops.client_request at hstep
  dsimp only at hstep
  rw [hidx] at hstep; simp only [bind_ok] at hstep
  have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Session) st.sessions idx = ok s := by
    rw [alloc.vec.Vec.index_slice_index, ← hseq]
    obtain ⟨x, hx, hxeq⟩ := spec_exists_ok (alloc.vec.Vec.index_usize_spec st.sessions idx hi)
    rwa [hxeq] at hx
  rw [hget] at hstep; simp only [bind_ok] at hstep
  have hneq : ¬((s.owner_conn != conn) = true) := by simp [hown]
  rw [ite_false_of hneq] at hstep
  rcases hph with hp | hp | hp | hp <;>
    (rw [hp] at hstep; dsimp only at hstep; exact Prod.mk.inj (Result.ok_injective hstep.symm))

theorem apply_fault_ne_dispatch_infer {st st' : PolicyState} {idx : Std.Usize}
    {sid sid2 jid maxTok : Std.U64} {ep model : Std.U32} {prompt : alloc.vec.Vec Std.U8}
    (h : actions.apply_fault st idx sid =
      ok (PolicyEffect.DispatchInfer sid2 jid ep model maxTok prompt, st')) : False := by
  unfold actions.apply_fault at h
  obtain ⟨_, _, h1⟩ := bind_eq_ok h
  obtain ⟨o, _, h2⟩ := bind_eq_ok h1
  cases o with
  | none => obtain ⟨_, _, hr⟩ := bind_eq_ok h2; cases (Prod.mk.inj (Result.ok_injective hr)).1
  | some _ =>
    obtain ⟨o1, _, h3⟩ := bind_eq_ok h2
    cases o1 with
    | none => obtain ⟨_, _, hr⟩ := bind_eq_ok h3; cases (Prod.mk.inj (Result.ok_injective hr)).1
    | some _ =>
      obtain ⟨o2, _, h4⟩ := bind_eq_ok h3
      cases o2 with
      | none => obtain ⟨_, _, hr⟩ := bind_eq_ok h4; cases (Prod.mk.inj (Result.ok_injective hr)).1
      | some _ =>
        obtain ⟨o3, _, h5⟩ := bind_eq_ok h4
        cases o3 with
        | none => obtain ⟨_, _, hr⟩ := bind_eq_ok h5; cases (Prod.mk.inj (Result.ok_injective hr)).1
        | some _ =>
          obtain ⟨⟨_, _⟩, _, hr⟩ := bind_eq_ok h5
          cases (Prod.mk.inj (Result.ok_injective hr)).1

theorem apply_terminal_ne_dispatch_infer {st st' : PolicyState} {idx : Std.Usize}
    {sid fuel sid2 jid maxTok : Std.U64} {kind : TerminalKind} {reply prompt : alloc.vec.Vec Std.U8}
    {ep model : Std.U32}
    (h : actions.apply_terminal st idx sid kind reply fuel =
      ok (PolicyEffect.DispatchInfer sid2 jid ep model maxTok prompt, st')) : False := by
  unfold actions.apply_terminal at h
  obtain ⟨_, _, h1⟩ := bind_eq_ok h
  obtain ⟨o, _, h2⟩ := bind_eq_ok h1
  cases o with
  | none => exact apply_fault_ne_dispatch_infer h2
  | some _ =>
    obtain ⟨o1, _, h3⟩ := bind_eq_ok h2
    cases o1 with
    | none => exact apply_fault_ne_dispatch_infer h3
    | some _ =>
      obtain ⟨o2, _, h4⟩ := bind_eq_ok h3
      cases o2 with
      | none => exact apply_fault_ne_dispatch_infer h4
      | some _ =>
        obtain ⟨o3, _, h5⟩ := bind_eq_ok h4
        cases o3 with
        | none => exact apply_fault_ne_dispatch_infer h5
        | some _ =>
          obtain ⟨⟨_, _⟩, _, hr⟩ := bind_eq_ok h5
          cases (Prod.mk.inj (Result.ok_injective hr)).1

theorem proof_infer_approved_and_within_budget : Prop_InferApprovedAndWithinBudget := by
  intro st st' sid inv now fuel act jid maxTok ep model prompt hwf hstep
  change actions.executor_action st sid inv now fuel act =
    ok (PolicyEffect.DispatchInfer sid jid ep model maxTok prompt, st') at hstep
  unfold actions.executor_action at hstep
  obtain ⟨oi, hoi, h1⟩ := bind_eq_ok hstep
  cases oi with
  | none => cases (Prod.mk.inj (Result.ok_injective h1)).1
  | some idx =>
    have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
    obtain ⟨hi, hsid, _⟩ := hidx
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    obtain ⟨_, hs1eq⟩ := vec_index_eq_ok hs1
    have hfind_s1 : findSession st sid = some s1 := by
      rw [hs1eq, ← hsid]; exact findSession_eq_some_of_idx hwf hi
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
        | none => exact (apply_fault_ne_dispatch_infer h5).elim
        | some _ =>
          obtain ⟨o3, _, h6⟩ := bind_eq_ok h5
          cases o3 with
          | none => exact (apply_fault_ne_dispatch_infer h6).elim
          | some v1 =>
            dsimp only at h6
            by_cases hmf : v1 > we.max_turn_fuel
            · rw [ite_true_of hmf] at h6; exact (apply_fault_ne_dispatch_infer h6).elim
            rw [ite_false_of hmf] at h6
            obtain ⟨o4, _, h7⟩ := bind_eq_ok h6
            cases o4 with
            | none => exact (apply_fault_ne_dispatch_infer h7).elim
            | some _ =>
              cases act with
              | Yielded =>
                obtain ⟨o5, _, h8⟩ := bind_eq_ok h7
                cases o5 with
                | none => exact (apply_fault_ne_dispatch_infer h8).elim
                | some _ =>
                  obtain ⟨o6, _, h9⟩ := bind_eq_ok h8
                  cases o6 with
                  | none => exact (apply_fault_ne_dispatch_infer h9).elim
                  | some _ =>
                    obtain ⟨o7, _, h10⟩ := bind_eq_ok h9
                    cases o7 with
                    | none => exact (apply_fault_ne_dispatch_infer h10).elim
                    | some _ =>
                      obtain ⟨o8, _, h11⟩ := bind_eq_ok h10
                      cases o8 with
                      | none => exact (apply_fault_ne_dispatch_infer h11).elim
                      | some _ =>
                        obtain ⟨o9, _, h12⟩ := bind_eq_ok h11
                        cases o9 with
                        | none => exact (apply_fault_ne_dispatch_infer h12).elim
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
                · rw [ite_true_of hb] at h8; exact (apply_fault_ne_dispatch_infer h8).elim
                rw [ite_false_of hb] at h8
                obtain ⟨⟨_, _⟩, _, hr⟩ := bind_eq_ok h8
                cases (Prod.mk.inj (Result.ok_injective hr)).1
              | Reply _ => exact (apply_terminal_ne_dispatch_infer h7).elim
              | Done => exact (apply_terminal_ne_dispatch_infer h7).elim
              | Trap => exact (apply_fault_ne_dispatch_infer h7).elim
              | Infer ep0 m0 mt0 p0 =>
                dsimp only at h7
                by_cases hep : ep0 > st.cfg.max_allowed_endpoint_id
                · rw [ite_true_of hep] at h7; exact (apply_fault_ne_dispatch_infer h7).elim
                rw [ite_false_of hep] at h7
                by_cases hmod : m0 > st.cfg.max_allowed_model_id
                · rw [ite_true_of hmod] at h7; exact (apply_fault_ne_dispatch_infer h7).elim
                rw [ite_false_of hmod] at h7
                obtain ⟨o5, ho5, h8⟩ := bind_eq_ok h7
                have ho5_eq := lift_eq_ok ho5
                cases hca : o5 with
                | none => rw [hca] at h8; dsimp only at h8; exact (apply_fault_ne_dispatch_infer h8).elim
                | some v3 =>
                  rw [hca] at h8 ho5_eq; dsimp only at h8
                  by_cases htb : v3 > s1.token_budget
                  · rw [ite_true_of htb] at h8; exact (apply_fault_ne_dispatch_infer h8).elim
                  rw [ite_false_of htb] at h8
                  by_cases hj0 : st.next_job_id = 0#u64
                  · rw [ite_true_of hj0] at h8; exact (apply_fault_ne_dispatch_infer h8).elim
                  rw [ite_false_of hj0] at h8
                  by_cases hjm : st.next_job_id = core.num.U64.MAX
                  · rw [ite_true_of hjm] at h8; exact (apply_fault_ne_dispatch_infer h8).elim
                  rw [ite_false_of hjm] at h8
                  obtain ⟨_, _, h9⟩ := bind_eq_ok h8
                  obtain ⟨⟨_, _⟩, _, hr⟩ := bind_eq_ok h9
                  have hpe := (Prod.mk.inj (Result.ok_injective hr)).1
                  injection hpe with _ _ hep_eq hm_eq hmt_eq _
                  subst hep_eq; subst hm_eq; subst hmt_eq
                  have hv3 := checked_add_u64_some ho5_eq.symm
                  have hep' : ep0.val ≤ st.cfg.max_allowed_endpoint_id.val := by
                    simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at hep; exact hep
                  have hmod' : m0.val ≤ st.cfg.max_allowed_model_id.val := by
                    simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at hmod; exact hmod
                  have htb' : v3.val ≤ s1.token_budget.val := by
                    simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at htb; exact htb
                  exact ⟨hep', hmod', s1, hfind_s1, by omega⟩
    · rw [ite_false_of hrun] at h2; cases (Prod.mk.inj (Result.ok_injective h2)).1

theorem proof_job_completion_consumed_once : Prop_JobCompletionConsumedOnce := by
  intro st st1 st2 sid jid now1 now2 tok1 tok2 ok1 ok2 resp1 resp2 eff1 eff2 hwf h1 hnotrej h2
  have hnr : ¬∃ r, eff1 = PolicyEffect.Rejected r := by rw [hnotrej]; exact id
  have hwf1 : WellFormed st1 := (step_summary hwf h1).1
  have hpost : ∃ s', findSession st1 sid = some s' ∧ s'.phase ≠ SessionPhase.Waiting := by
    change actions.infer_complete st sid jid now1 tok1 ok1 resp1 = ok (eff1, st1) at h1
    unfold actions.infer_complete at h1
    obtain ⟨oi, hoi, hb1⟩ := bind_eq_ok h1
    cases oi with
    | none => exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb1)).1.symm⟩).elim
    | some idx =>
      have hidx := spec_eq_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid) hoi
      simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hidx
      obtain ⟨hi, hsid, _⟩ := hidx
      obtain ⟨s1, _, hb2⟩ := bind_eq_ok hb1
      rw [is_phase_waiting_eq] at hb2; simp only [bind_ok] at hb2
      by_cases hw : decide (s1.phase = SessionPhase.Waiting) = true
      · rw [ite_true_of hw] at hb2
        by_cases hj0 : jid = 0#u64
        · rw [ite_true_of hj0] at hb2; exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb2)).1.symm⟩).elim
        rw [ite_false_of hj0] at hb2
        by_cases hjne : (s1.active_job != jid) = true
        · rw [ite_true_of hjne] at hb2; exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb2)).1.symm⟩).elim
        rw [ite_false_of hjne] at hb2
        obtain ⟨o1, _, hb3⟩ := bind_eq_ok hb2
        cases o1 with
        | none =>
          obtain ⟨stx, hcl, hr⟩ := bind_eq_ok hb3
          have hst1 := (Prod.mk.inj (Result.ok_injective hr)).2; subst hst1
          obtain ⟨hi', rfl⟩ := close_at_eq_ok hcl
          exact ⟨closedSession (st.sessions.val[idx.val]'hi'),
            by rw [← hsid]; apply findSession_set_eq hwf hi'; rfl, by simp [closedSession]⟩
        | some v =>
          dsimp only at hb3
          by_cases htb : v > s1.token_budget
          · rw [ite_true_of htb] at hb3
            obtain ⟨stx, hcl, hr⟩ := bind_eq_ok hb3
            have hst1 := (Prod.mk.inj (Result.ok_injective hr)).2; subst hst1
            obtain ⟨hi', rfl⟩ := close_at_eq_ok hcl
            exact ⟨closedSession (st.sessions.val[idx.val]'hi'),
              by rw [← hsid]; apply findSession_set_eq hwf hi'; rfl, by simp [closedSession]⟩
          rw [ite_false_of htb] at hb3
          obtain ⟨_, _, hb4⟩ := bind_eq_ok hb3
          obtain ⟨o2, _, hb5⟩ := bind_eq_ok hb4
          cases o2 with
          | none =>
            obtain ⟨stx, hcl, hr⟩ := bind_eq_ok hb5
            have hst1 := (Prod.mk.inj (Result.ok_injective hr)).2; subst hst1
            obtain ⟨hi', rfl⟩ := close_at_eq_ok hcl
            exact ⟨closedSession (st.sessions.val[idx.val]'hi'),
              by rw [← hsid]; apply findSession_set_eq hwf hi'; rfl, by simp [closedSession]⟩
          | some v1 =>
            obtain ⟨⟨s2, back⟩, hmut, hr⟩ := bind_eq_ok hb5
            obtain ⟨hi', hs2eq, hback⟩ := vec_index_mut_eq_ok hmut
            have hst1 := (Prod.mk.inj (Result.ok_injective hr)).2
            subst hst1; subst hs2eq; subst hback
            exact ⟨_, by rw [← hsid]; apply findSession_set_eq hwf hi'; rfl, by intro hc; cases hc⟩
      · rw [ite_false_of hw] at hb2; exact (hnr ⟨_, (Prod.mk.inj (Result.ok_injective hb2)).1.symm⟩).elim
  obtain ⟨s', hfind', hne⟩ := hpost
  obtain ⟨idx2, hi2, hidx2, hseq2⟩ := find_session_idx_of_findSession hwf1 hfind'
  change actions.infer_complete st1 sid jid now2 tok2 ok2 resp2 = ok (eff2, st2) at h2
  unfold actions.infer_complete at h2
  dsimp only at h2
  rw [hidx2] at h2; simp only [bind_ok] at h2
  have hget2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Session) st1.sessions idx2 = ok s' := by
    rw [alloc.vec.Vec.index_slice_index, ← hseq2]
    obtain ⟨x, hx, hxeq⟩ := spec_exists_ok (alloc.vec.Vec.index_usize_spec st1.sessions idx2 hi2)
    rwa [hxeq] at hx
  rw [hget2] at h2; simp only [bind_ok, is_phase_waiting_eq] at h2
  have hfalse : ¬(decide (s'.phase = SessionPhase.Waiting) = true) := by simpa using hne
  rw [ite_false_of hfalse] at h2
  exact ⟨RejectReason.InvalidPhase, (Prod.mk.inj (Result.ok_injective h2)).1.symm⟩

end Proofs
