import Proofs.Helpers

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem provider_worker_count_spec (workers : Slice WorkerEntry) (pid : Std.U64) :
    helpers.provider_worker_count workers pid ⦃ c =>
      c.val = (workers.val.filter (fun w => w.provider_id == pid)).length ⦄ := by
  unfold helpers.provider_worker_count helpers.provider_worker_count_loop
  apply loop.spec_decr_nat
    (measure := fun p => workers.length - p.2.val)
    (inv := fun p => p.2.val ≤ workers.length ∧
      p.1.val = ((workers.val.take p.2.val).filter (fun w => w.provider_id == pid)).length)
  · rintro ⟨cnt, i⟩ ⟨hle, hcnt⟩
    dsimp only at hle hcnt
    unfold helpers.provider_worker_count_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : i.val < workers.length := by simpa using hlt
      have hlen := workers.length_ineq
      have hcnt_le : cnt.val ≤ i.val := by
        rw [hcnt]
        calc ((workers.val.take i.val).filter _).length
            ≤ (workers.val.take i.val).length := List.length_filter_le _ _
          _ ≤ i.val := List.length_take_le _ _
      apply spec_bind (Slice.index_usize_spec workers i hlt')
      intro w hw
      have hstep : (if w.provider_id = pid then cnt + 1#usize else ok cnt) ⦃ cnt1 =>
          cnt1.val = cnt.val + if w.provider_id = pid then 1 else 0 ⦄ := by
        split_ifs with hp
        · have : (cnt + 1#usize) ⦃ c1 => c1.val = cnt.val + 1 ⦄ := by step; assumption
          exact this
        · simp
      apply spec_bind hstep
      intro cnt1 hcnt1
      have hadd : (i + 1#usize) ⦃ i2 => i2.val = i.val + 1 ⦄ := by step; assumption
      apply spec_bind hadd
      intro i2 hi2
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hi2, List.take_succ_eq_append_getElem hlt', List.filter_append, List.length_append,
        ← hw, hcnt1, hcnt]
      by_cases hp : w.provider_id = pid <;> simp [hp]
    · simp only [spec_ok]
      have hge : workers.length ≤ i.val := by
        simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hlt
        exact hlt
      have hieq : i.val = workers.length := by omega
      rw [hcnt, hieq, List.take_length]
  · simp

theorem active_session_count_spec (sessions : Slice Session) :
    helpers.active_session_count sessions ⦃ c =>
      c.val = (sessions.val.filter (fun s => isActivePhase s.phase)).length ⦄ := by
  unfold helpers.active_session_count helpers.active_session_count_loop
  apply loop.spec_decr_nat
    (measure := fun p => sessions.length - p.2.val)
    (inv := fun p => p.2.val ≤ sessions.length ∧
      p.1.val = ((sessions.val.take p.2.val).filter (fun s => isActivePhase s.phase)).length)
  · rintro ⟨cnt, i⟩ ⟨hle, hcnt⟩
    dsimp only at hle hcnt
    unfold helpers.active_session_count_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : i.val < sessions.length := by simpa using hlt
      have hlen := sessions.length_ineq
      have hcnt_le : cnt.val ≤ i.val := by
        rw [hcnt]
        calc ((sessions.val.take i.val).filter _).length
            ≤ (sessions.val.take i.val).length := List.length_filter_le _ _
          _ ≤ i.val := List.length_take_le _ _
      apply spec_bind (Slice.index_usize_spec sessions i hlt')
      intro s hs
      rw [is_active_eq]
      simp only [bind_ok]
      have hstep : (if isActivePhase s.phase = true then cnt + 1#usize else ok cnt) ⦃ cnt1 =>
          cnt1.val = cnt.val + if isActivePhase s.phase = true then 1 else 0 ⦄ := by
        split_ifs with ha
        · have : (cnt + 1#usize) ⦃ c1 => c1.val = cnt.val + 1 ⦄ := by step; assumption
          exact this
        · simp
      apply spec_bind hstep
      intro cnt1 hcnt1
      have hadd : (i + 1#usize) ⦃ i2 => i2.val = i.val + 1 ⦄ := by step; assumption
      apply spec_bind hadd
      intro i2 hi2
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hi2, List.take_succ_eq_append_getElem hlt', List.filter_append, List.length_append,
        ← hs, hcnt1, hcnt]
      cases ha : isActivePhase s.phase <;> simp [ha]
    · simp only [spec_ok]
      have hge : sessions.length ≤ i.val := by
        simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hlt
        exact hlt
      have hieq : i.val = sessions.length := by omega
      rw [hcnt, hieq, List.take_length]
  · simp

theorem core_reserved_rate_spec (sessions : Slice Session) (core_id : Std.U32) :
    helpers.core_reserved_rate sessions core_id ⦃ res =>
      match res with
      | some r =>
        r.val = (sessions.val.filter (fun s => isActivePhase s.phase && s.assigned_core == core_id)).foldl
          (fun acc s => acc + s.reserved_rate.val) 0
      | none => True ⦄ := by
  unfold helpers.core_reserved_rate helpers.core_reserved_rate_loop
  apply loop.spec_decr_nat
    (measure := fun p => sessions.length - p.2.val)
    (inv := fun p => p.2.val ≤ sessions.length ∧
      p.1.val = ((sessions.val.take p.2.val).filter
        (fun s => isActivePhase s.phase && s.assigned_core == core_id)).foldl
        (fun acc s => acc + s.reserved_rate.val) 0)
  · rintro ⟨tot, i⟩ ⟨hle, htot⟩
    dsimp only at hle htot
    unfold helpers.core_reserved_rate_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : i.val < sessions.length := by simpa using hlt
      have hlen := sessions.length_ineq
      have hadd : (i + 1#usize) ⦃ i2 => i2.val = i.val + 1 ⦄ := by step; assumption
      apply spec_bind (Slice.index_usize_spec sessions i hlt')
      intro s hs
      rw [is_active_eq]
      simp only [bind_ok]
      split_ifs with ha hc
      · simp only [lift, bind_ok]
        cases hchk : U64.checked_add tot s.reserved_rate with
        | none => simp
        | some v =>
          apply spec_bind hadd
          intro i2 hi2
          simp only [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hi2, List.take_succ_eq_append_getElem hlt', List.filter_append, List.foldl_append,
            ← hs, checked_add_u64_some hchk, htot]
          simp [ha, hc]
      · apply spec_bind hadd
        intro i2 hi2
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi2, List.take_succ_eq_append_getElem hlt', List.filter_append, List.foldl_append,
          ← hs, htot]
        simp [ha, hc]
      · apply spec_bind hadd
        intro i2 hi2
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi2, List.take_succ_eq_append_getElem hlt', List.filter_append, List.foldl_append,
          ← hs, htot]
        simp [ha]
    · simp only [spec_ok]
      have hge : sessions.length ≤ i.val := by
        simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hlt
        exact hlt
      have hieq : i.val = sessions.length := by omega
      rw [htot, hieq, List.take_length]
  · simp

theorem total_reserved_ram_spec (sessions : Slice Session) :
    helpers.total_reserved_ram sessions ⦃ res =>
      match res with
      | some r =>
        r.val = (sessions.val.filter (fun s => isActivePhase s.phase)).foldl
          (fun acc s => acc + s.reserved_ram_mb.val) 0
      | none => True ⦄ := by
  unfold helpers.total_reserved_ram helpers.total_reserved_ram_loop
  apply loop.spec_decr_nat
    (measure := fun p => sessions.length - p.2.val)
    (inv := fun p => p.2.val ≤ sessions.length ∧
      p.1.val = ((sessions.val.take p.2.val).filter
        (fun s => isActivePhase s.phase)).foldl
        (fun acc s => acc + s.reserved_ram_mb.val) 0)
  · rintro ⟨tot, i⟩ ⟨hle, htot⟩
    dsimp only at hle htot
    unfold helpers.total_reserved_ram_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : i.val < sessions.length := by simpa using hlt
      have hlen := sessions.length_ineq
      have hadd : (i + 1#usize) ⦃ i2 => i2.val = i.val + 1 ⦄ := by step; assumption
      apply spec_bind (Slice.index_usize_spec sessions i hlt')
      intro s hs
      rw [is_active_eq]
      simp only [bind_ok]
      split_ifs with ha
      · simp only [lift, bind_ok]
        cases hchk : U64.checked_add tot s.reserved_ram_mb with
        | none => simp
        | some v =>
          apply spec_bind hadd
          intro i2 hi2
          simp only [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hi2, List.take_succ_eq_append_getElem hlt', List.filter_append, List.foldl_append,
            ← hs, checked_add_u64_some hchk, htot]
          simp [ha]
      · apply spec_bind hadd
        intro i2 hi2
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi2, List.take_succ_eq_append_getElem hlt', List.filter_append, List.foldl_append,
          ← hs, htot]
        simp [ha]
    · simp only [spec_ok]
      have hge : sessions.length ≤ i.val := by
        simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hlt
        exact hlt
      have hieq : i.val = sessions.length := by omega
      rw [htot, hieq, List.take_length]
  · simp

end Proofs
