import Proofs.FunctionalProofs

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem proof_new_is_well_formed : Prop_NewIsWellFormed := by
  intro cfg st h
  unfold PolicyState.new at h
  by_cases h1 : cfg.num_cores = 0#u32
  · rw [ite_true_of h1] at h; cases Result.ok_injective h
  rw [ite_false_of h1] at h
  by_cases h2 : cfg.load_bytes_per_ms = 0#u64
  · rw [ite_true_of h2] at h; cases Result.ok_injective h
  rw [ite_false_of h2] at h
  by_cases h3 : cfg.single_core_rate_cap > cfg.per_core_rate_cap
  · rw [ite_true_of h3] at h; cases Result.ok_injective h
  rw [ite_false_of h3] at h
  by_cases h4 : cfg.max_workers_per_provider > cfg.max_total_workers
  · rw [ite_true_of h4] at h; cases Result.ok_injective h
  rw [ite_false_of h4] at h
  have hst := Option.some.inj (Result.ok_injective h)
  subst hst
  have hnc : cfg.num_cores.val > 0 := by
    have : cfg.num_cores.val ≠ 0 := fun hz => h1 (by apply UScalar.eq_of_val_eq; simpa using hz)
    omega
  have hlb : cfg.load_bytes_per_ms.val > 0 := by
    have : cfg.load_bytes_per_ms.val ≠ 0 := fun hz => h2 (by apply UScalar.eq_of_val_eq; simpa using hz)
    omega
  have hsc : cfg.single_core_rate_cap.val ≤ cfg.per_core_rate_cap.val := by
    simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at h3; exact h3
  have hmw : cfg.max_workers_per_provider.val ≤ cfg.max_total_workers.val := by
    simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at h4; exact h4
  refine ⟨hnc, hlb, hsc, hmw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [alloc.vec.Vec.new]
  · intro pid; simp [providerWorkerCount, alloc.vec.Vec.new]
  · simp [activeSessionCount, alloc.vec.Vec.new]
  · simp [totalReservedRam, alloc.vec.Vec.new]
  · intro core _; simp [coreReservedRate, alloc.vec.Vec.new]
  · intro s hs; simp [alloc.vec.Vec.new] at hs
  · intro i j hi; simp [alloc.vec.Vec.new] at hi

theorem proof_session_immutable_fields : Prop_SessionImmutableFields := by
  intro st st' ev eff sid s hwf hstep hfind
  exact (step_summary hwf hstep).2.2.2.2.2.2.1 sid s hfind

theorem proof_provider_no_overwrite_or_evict : Prop_ProviderNoOverwriteOrEvict := by
  intro st st' ev eff w hwf hstep hw
  exact (step_summary hwf hstep).2.1 w hw

theorem proof_provider_quota_preserved : Prop_ProviderQuotaPreserved := by
  intro st st' ev eff pid hwf hstep
  exact (step_summary hwf hstep).2.2.1 pid

theorem proof_client_effects_route_only_to_owner : Prop_ClientEffectsRouteOnlyToOwner := by
  intro st st' ev eff hwf hstep
  exact (step_summary hwf hstep).2.2.2.2.2.2.2.2.2.2.2

theorem proof_cross_session_non_interference : Prop_CrossSessionNonInterference := by
  intro st st' ev eff sidA sidB hwf htgt hne hstep
  exact (step_summary hwf hstep).2.2.2.2.2.2.2.1 sidA sidB htgt hne

theorem proof_executor_action_cannot_mutate_other_session : Prop_ExecutorActionCannotMutateOtherSession := by
  intro st st' sidA sidB inv now fuel act eff hwf hne hstep
  exact proof_cross_session_non_interference st st'
    (PolicyEvent.ExecutorAction sidA inv now fuel act) eff sidA sidB hwf rfl hne hstep

theorem proof_starting_never_ready_before_release : Prop_StartingNeverReadyBeforeRelease := by
  intro st st' ev eff sid s s' hwf hstep h1 h2 hst hr
  exact (step_summary hwf hstep).2.2.2.2.2.2.2.2.2.1 sid s s' h1 h2 hst hr

theorem proof_holding_never_ready_before_release : Prop_HoldingNeverReadyBeforeRelease := by
  intro st st' ev eff sid s s' hwf hstep h1 h2 hh hr
  exact (step_summary hwf hstep).2.2.2.2.2.2.2.2.2.2.1 sid s s' h1 h2 hh hr

theorem proof_closed_is_absorbing : Prop_ClosedIsAbsorbing := by
  intro st st' ev eff sid s s' hwf hstep h1 h2 hcl
  exact (step_summary hwf hstep).2.2.2.2.2.2.2.2.1 sid s s' h1 h2 hcl

theorem proof_monotonic_ids : Prop_MonotonicIds := by
  intro st st' ev eff hwf hstep
  have hs := step_summary hwf hstep
  exact ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩

theorem proof_admission_invariant_preserved : Prop_AdmissionInvariantPreserved := by
  intro st st' ev eff hwf hstep
  exact (step_summary hwf hstep).1

end Proofs
