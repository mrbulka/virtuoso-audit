import Proofs.StepSummary

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem u64_add_one_eq_ok {a c : Std.U64} (hne : a ≠ core.num.U64.MAX) (h : (a + 1#u64) = ok c) :
    c.val = a.val + 1 := by
  have hneq : a.val ≠ core.num.U64.MAX.val := fun heq => hne (UScalar.eq_of_val_eq heq)
  have hmax : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.rMax, U64.numBits]
  have hle : a.val + 1 ≤ U64.max := by
    have hb := a.hBounds
    rw [hmax] at hneq
    simp only [U64.max, U64.numBits] at *
    omega
  have hsp : (a + 1#u64) ⦃ x => x.val = a.val + 1 ⦄ := by step; assumption
  exact spec_eq_ok hsp h

theorem u32_cast_usize_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

theorem lift_eq_ok {α : Type _} {x y : α} (h : lift x = ok y) : y = x :=
  (Result.ok_injective h).symm

theorem deploy_worker_summary {st st' : PolicyState} (hwf : WellFormed st)
    {pid art ram fuel : Std.U64} {d : Digest} {eff : PolicyEffect}
    (h : ops.deploy_worker st pid d art ram fuel = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.DeployWorker pid d art ram fuel) eff := by
  unfold ops.deploy_worker at h
  by_cases h0 : pid = 0#u64
  · rw [ite_true_of h0] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of h0] at h
  by_cases h1 : art = 0#u64
  · rw [ite_true_of h1] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of h1] at h
  by_cases h2 : ram = 0#u64
  · rw [ite_true_of h2] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of h2] at h
  by_cases h3 : fuel = 0#u64
  · rw [ite_true_of h3] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of h3] at h
  by_cases h4 : ram > st.cfg.max_total_ram_mb
  · rw [ite_true_of h4] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of h4] at h
  by_cases h5 : fuel > st.cfg.max_turn_fuel
  · rw [ite_true_of h5] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of h5] at h
  obtain ⟨b, hb, hrest⟩ := bind_eq_ok h
  by_cases h6 : b = true
  · rw [ite_true_of h6] at hrest; have := Result.ok_injective hrest; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of h6] at hrest
  obtain ⟨i1, hi1, hrest1⟩ := bind_eq_ok hrest
  have hi1_eq := lift_eq_ok hi1; subst hi1_eq
  by_cases hcap : alloc.vec.Vec.len st.workers ≥ UScalar.cast .Usize st.cfg.max_total_workers
  · rw [ite_true_of hcap] at hrest1; have := Result.ok_injective hrest1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of hcap] at hrest1
  obtain ⟨cnt, hcnt, hrest2⟩ := bind_eq_ok hrest1
  obtain ⟨i3, hi3, hrest3⟩ := bind_eq_ok hrest2
  have hi3_eq := lift_eq_ok hi3; subst hi3_eq
  by_cases hq : cnt ≥ UScalar.cast .Usize st.cfg.max_workers_per_provider
  · rw [ite_true_of hq] at hrest3; have := Result.ok_injective hrest3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of hq] at hrest3
  obtain ⟨v, hv, hret⟩ := bind_eq_ok hrest3
  have hret' := Result.ok_injective hret
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret'
  have hpush := vec_push_eq_ok hv
  have hcnt_val := spec_eq_ok (provider_worker_count_spec (alloc.vec.Vec.deref st.workers) pid) hcnt
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hcnt_val
  have hlen_lt : st.workers.val.length < st.cfg.max_total_workers.val := by
    simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length,
      u32_cast_usize_val, not_le] at hcap
    exact hcap
  have hcnt_lt : providerWorkerCount st pid < st.cfg.max_workers_per_provider.val := by
    simp only [ge_iff_le, UScalar.le_equiv, u32_cast_usize_val, not_le] at hq
    unfold providerWorkerCount
    omega
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := hwf
  have hpw : ∀ p, providerWorkerCount { st with workers := v } p ≤
      st.cfg.max_workers_per_provider.val := by
    intro p
    unfold providerWorkerCount
    rw [hpush, List.filter_append, List.length_append]
    by_cases hp : pid = p
    · subst hp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil, List.length_singleton]
      exact hcnt_lt
    · have hne : (pid == p) = false := beq_false_of_ne hp
      simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil, Nat.add_zero]
      exact w6 p
  have hwf' : WellFormed { st with workers := v } :=
    ⟨w1, w2, w3, w4, by rw [hpush, List.length_append]; simp; omega, hpw, w7, w8, w9, w10, w11⟩
  refine ⟨hwf', fun w hw => by rw [hpush]; exact List.mem_append_left _ hw, hpw,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    fun sid s hs => ⟨s, hs, sessionImmutableEq_refl s⟩,
    fun _ _ ht => by simp [eventTargetSession] at ht, ?_, ?_, ?_, trivial⟩
  · intro sid s s0 hs hs0 hcl
    change findSession st sid = some s0 at hs0
    rw [hs] at hs0; cases hs0
    exact ⟨hcl, (w10 s (List.mem_of_find?_eq_some hs)).2.2.2.2.2.2.2.2 hcl⟩
  · intro sid s s0 hs hs0 hst hr
    change findSession st sid = some s0 at hs0
    rw [hs] at hs0; cases hs0; rw [hst] at hr; cases hr
  · intro sid s s0 hs hs0 hh hr
    change findSession st sid = some s0 at hs0
    rw [hs] at hs0; cases hs0; rw [hh] at hr; cases hr

theorem open_session_summary {st st' : PolicyState} (hwf : WellFormed st)
    {conn pid rrate rram rtok now : Std.U64} {d : Digest} {rcore : Std.U32} {eff : PolicyEffect}
    (h : ops.open_session st conn pid d rcore rrate rram rtok now = ok (eff, st')) :
    StepSummary st st' (PolicyEvent.OpenSession conn pid d rcore rrate rram rtok now) eff := by
  unfold ops.open_session at h
  by_cases hc0 : conn = 0#u64
  · rw [ite_true_of hc0] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of hc0] at h
  by_cases hrr0 : rrate = 0#u64
  · rw [ite_true_of hrr0] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of hrr0] at h
  by_cases hram0 : rram = 0#u64
  · rw [ite_true_of hram0] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of hram0] at h
  by_cases hrcap : rrate > st.cfg.single_core_rate_cap
  · rw [ite_true_of hrcap] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of hrcap] at h
  by_cases hcore : rcore ≥ st.cfg.num_cores
  · rw [ite_true_of hcore] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of hcore] at h
  by_cases htok : rtok > st.cfg.max_infer_tokens
  · rw [ite_true_of htok] at h; have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  rw [ite_false_of htok] at h
  obtain ⟨ow, how, h1⟩ := bind_eq_ok h
  cases ow with
  | none => have := Result.ok_injective h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
  | some wi =>
    obtain ⟨we, hwe, h2⟩ := bind_eq_ok h1
    by_cases hwram : rram > we.max_ram_mb
    · rw [ite_true_of hwram] at h2; have := Result.ok_injective h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
    rw [ite_false_of hwram] at h2
    obtain ⟨ac, hac, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h3b⟩ := bind_eq_ok h3
    have hi2_eq := lift_eq_ok hi2; subst hi2_eq
    by_cases hms : ac ≥ UScalar.cast .Usize st.cfg.max_sessions
    · rw [ite_true_of hms] at h3b; have := Result.ok_injective h3b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
    rw [ite_false_of hms] at h3b
    obtain ⟨ocr, hocr, h4⟩ := bind_eq_ok h3b
    cases ocr with
    | none => have := Result.ok_injective h4; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
    | some cr =>
      obtain ⟨o2, ho2, h4b⟩ := bind_eq_ok h4
      have ho2_eq := lift_eq_ok ho2
      cases hca : o2 with
      | none =>
        rw [hca] at h4b; dsimp only at h4b
        have := Result.ok_injective h4b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
      | some ncr =>
        rw [hca] at h4b ho2_eq; dsimp only at h4b
        by_cases hcr_cap : ncr > st.cfg.per_core_rate_cap
        · rw [ite_true_of hcr_cap] at h4b; have := Result.ok_injective h4b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
        rw [ite_false_of hcr_cap] at h4b
        obtain ⟨otr, hotr, h5⟩ := bind_eq_ok h4b
        cases otr with
        | none => have := Result.ok_injective h5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
        | some tr =>
          obtain ⟨o4, ho4, h5b⟩ := bind_eq_ok h5
          have ho4_eq := lift_eq_ok ho4
          cases hta : o4 with
          | none =>
            rw [hta] at h5b; dsimp only at h5b
            have := Result.ok_injective h5b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
          | some ntr =>
            rw [hta] at h5b ho4_eq; dsimp only at h5b
            by_cases htr_cap : ntr > st.cfg.max_total_ram_mb
            · rw [ite_true_of htr_cap] at h5b; have := Result.ok_injective h5b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
            rw [ite_false_of htr_cap] at h5b
            by_cases hns0 : st.next_session_id = 0#u64
            · rw [ite_true_of hns0] at h5b; have := Result.ok_injective h5b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
            rw [ite_false_of hns0] at h5b
            by_cases hnsmax : st.next_session_id = core.num.U64.MAX
            · rw [ite_true_of hnsmax] at h5b; have := Result.ok_injective h5b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact stepSummary_noop hwf _ _ trivial
            rw [ite_false_of hnsmax] at h5b
            obtain ⟨nsid, hnsid, h6⟩ := bind_eq_ok h5b
            obtain ⟨v2, hv2, hret⟩ := bind_eq_ok h6
            have hret' := Result.ok_injective hret
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret'
            have hpush := vec_push_eq_ok hv2
            have hnsid_val := u64_add_one_eq_ok hnsmax hnsid
            have hac_val := spec_eq_ok (active_session_count_spec (alloc.vec.Vec.deref st.sessions)) hac
            have hcr_val := spec_eq_ok (core_reserved_rate_spec (alloc.vec.Vec.deref st.sessions) rcore) hocr
            have htr_val := spec_eq_ok (total_reserved_ram_spec (alloc.vec.Vec.deref st.sessions)) hotr
            simp only [alloc.vec.Vec.deref, Slice.from_val] at hac_val hcr_val htr_val
            have hncr_val := checked_add_u64_some ho2_eq.symm
            have hntr_val := checked_add_u64_some ho4_eq.symm
            obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := hwf
            set sNew : Session := {
              session_id := st.next_session_id, owner_conn := conn, provider_id := pid,
              worker_digest := we.digest, assigned_core := rcore, reserved_rate := rrate,
              reserved_ram_mb := rram, token_budget := rtok, phase := SessionPhase.Starting,
              init_done := false, open_failed := false, open_start_ms := now,
              open_release_ms := now, active_invocation := 0#u64, active_job := 0#u64,
              turn_start_ms := 0#u64, segment_start_ms := 0#u64, segment_fuel := 0#u64,
              turn_fuel := 0#u64, infer_wait_total_ms := 0#u64, infer_start_ms := 0#u64,
              turn_release_ms := 0#u64, tokens_used := 0#u64, pending_terminal := TerminalKind.None,
              pending_reply := alloc.vec.Vec.new Std.U8, state_buf := alloc.vec.Vec.new Std.U8 }
            have hconn_pos : conn.val > 0 := by
              have : conn.val ≠ 0 := fun hz => hc0 (by apply UScalar.eq_of_val_eq; simpa using hz)
              omega
            have hrrate_pos : rrate.val > 0 := by
              have : rrate.val ≠ 0 := fun hz => hrr0 (by apply UScalar.eq_of_val_eq; simpa using hz)
              omega
            have hns_pos : st.next_session_id.val > 0 := by
              have : st.next_session_id.val ≠ 0 := fun hz => hns0 (by apply UScalar.eq_of_val_eq; simpa using hz)
              omega
            have hrrate_le : rrate.val ≤ st.cfg.single_core_rate_cap.val := by
              simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at hrcap; exact hrcap
            have hcore_lt : rcore.val < st.cfg.num_cores.val := by
              simp only [ge_iff_le, UScalar.le_equiv, not_le] at hcore; exact hcore
            have hms_lt : ac.val < st.cfg.max_sessions.val := by
              simp only [ge_iff_le, UScalar.le_equiv, u32_cast_usize_val, not_le] at hms; exact hms
            have hcr_le : ncr.val ≤ st.cfg.per_core_rate_cap.val := by
              simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at hcr_cap; exact hcr_cap
            have htr_le : ntr.val ≤ st.cfg.max_total_ram_mb.val := by
              simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at htr_cap; exact htr_cap
            have hwf' : WellFormed { st with sessions := v2, next_session_id := nsid } := by
              refine ⟨w1, w2, w3, w4, w5, w6, ?_, ?_, ?_, ?_, ?_⟩
              · unfold activeSessionCount
                dsimp only; rw [hpush, List.filter_append, List.length_append]
                have hsact : List.filter (fun s => isActivePhase s.phase) [sNew] = [sNew] := by simp [sNew, isActivePhase]
                rw [hsact, List.length_singleton]; omega
              · unfold totalReservedRam
                dsimp only; rw [hpush, List.filter_append, List.foldl_append]
                have hsact : List.filter (fun s => isActivePhase s.phase) [sNew] = [sNew] := by simp [sNew, isActivePhase]
                rw [hsact, List.foldl_cons, List.foldl_nil]; simp only [sNew]; omega
              · intro c hc
                unfold coreReservedRate
                dsimp only; rw [hpush, List.filter_append, List.foldl_append]
                by_cases hce : rcore = c
                · subst hce
                  have hsact : List.filter (fun s => isActivePhase s.phase && s.assigned_core == rcore) [sNew] = [sNew] := by simp [sNew, isActivePhase]
                  rw [hsact, List.foldl_cons, List.foldl_nil]; simp only [sNew]; omega
                · have hne : (rcore == c) = false := beq_false_of_ne hce
                  have hsact : List.filter (fun s => isActivePhase s.phase && s.assigned_core == c) [sNew] = [] := by simp [sNew, isActivePhase, hne]
                  rw [hsact, List.foldl_nil]; exact w9 c hc
              · intro s hs
                dsimp only at hs ⊢; rw [hpush, List.mem_append, List.mem_singleton] at hs
                rcases hs with hmem | rfl
                · have hm := w10 s hmem
                  exact ⟨hm.1, by omega, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
                    hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
                · refine ⟨hns_pos, by simp only [sNew]; omega, hconn_pos, hcore_lt,
                    hrrate_pos, hrrate_le, by simp [sNew], by simp [sNew, alloc.vec.Vec.new],
                    fun hcl => by cases hcl⟩
              · intro i j hi hj heq
                dsimp only at hi hj heq
                simp only [hpush] at hi hj heq
                have hlen : (st.sessions.val ++ [sNew]).length = st.sessions.val.length + 1 := by simp
                by_cases hi1 : i < st.sessions.val.length
                · by_cases hj1 : j < st.sessions.val.length
                  · rw [List.getElem_append_left hi1, List.getElem_append_left hj1] at heq
                    exact w11 i j hi1 hj1 heq
                  · have hjeq : j = st.sessions.val.length := by omega
                    subst hjeq
                    rw [List.getElem_append_left hi1, List.getElem_append_right (Nat.le_refl _)] at heq
                    simp [sNew] at heq
                    have hlt := (w10 (st.sessions.val[i]'hi1) (List.getElem_mem hi1)).2.1
                    rw [heq] at hlt; omega
                · have hieq : i = st.sessions.val.length := by omega
                  subst hieq
                  by_cases hj1 : j < st.sessions.val.length
                  · rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left hj1] at heq
                    simp [sNew] at heq
                    have hlt := (w10 (st.sessions.val[j]'hj1) (List.getElem_mem hj1)).2.1
                    rw [← heq] at hlt; omega
                  · omega
            have hfind_old : ∀ sid s, findSession st sid = some s →
                findSession { st with sessions := v2, next_session_id := nsid } sid = some s := by
              intro sid s hs
              have hmem := List.mem_of_find?_eq_some hs
              have hsid_eq : s.session_id = sid := by
                have hp := List.find?_some hs; simpa using hp
              have hlt := (w10 s hmem).2.1
              have hne : sNew.session_id ≠ sid := by
                intro heq; simp only [sNew] at heq; rw [← hsid_eq] at heq; rw [heq] at hlt; omega
              unfold findSession
              rw [hpush, list_find?_append_of_not_mem st.sessions.val sNew
                (fun s => s.session_id == sid) (beq_false_of_ne hne)]
              exact hs
            refine ⟨hwf', fun _ hw => hw, w6, by dsimp only; omega,
              Nat.le_refl _, Nat.le_refl _,
              fun sid s hs => ⟨s, hfind_old sid s hs, sessionImmutableEq_refl s⟩,
              fun _ _ ht => by simp [eventTargetSession] at ht, ?_, ?_, ?_, trivial⟩
            · intro sid s s0 hs hs0 hcl
              rw [hfind_old sid s hs] at hs0; cases hs0
              exact ⟨hcl, (w10 s (List.mem_of_find?_eq_some hs)).2.2.2.2.2.2.2.2 hcl⟩
            · intro sid s s0 hs hs0 hst hr
              rw [hfind_old sid s hs] at hs0; cases hs0; rw [hst] at hr; cases hr
            · intro sid s s0 hs hs0 hh hr
              rw [hfind_old sid s hs] at hs0; cases hs0; rw [hh] at hr; cases hr

end Proofs
