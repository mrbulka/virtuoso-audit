import Properties

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem spec_eq_ok {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) {x : α} (heq : m = ok x) : P x := by
  subst heq
  simpa using h

theorem ite_true_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem ite_false_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

theorem spec_exists_ok {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem bind_eq_ok {α β : Type _} {m : Result α} {k : α → Result β} {y : β}
    (h : Std.bind m k = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis i k' => simp at h
  | div => simp at h

theorem checked_add_u64_some {a b v : Std.U64}
    (h : U64.checked_add a b = some v) : v.val = a.val + b.val := by
  have hspec := U64.checked_add_bv_spec a b
  rw [h] at hspec
  exact hspec.2.1

theorem vec_index_eq_ok {α : Type _} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val]'hi := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  cases hget : v.val[i.val]? with
  | none => simp [hget] at h
  | some y =>
    simp [hget] at h
    have hi : i.val < v.val.length := (List.getElem?_eq_some_iff.mp hget).1
    have hy : v.val[i.val]'hi = y := (List.getElem?_eq_some_iff.mp hget).2
    exact ⟨hi, by rw [← h, hy]⟩

theorem vec_index_mut_eq_ok {α : Type _} {v : alloc.vec.Vec α} {i : Std.Usize}
    {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val]'hi ∧ back = v.set i := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨y, hy, hret⟩ := bind_eq_ok h
  have hy' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok y := by
    simpa [alloc.vec.Vec.index_slice_index] using hy
  obtain ⟨hi, hyeq⟩ := vec_index_eq_ok hy'
  simp at hret
  exact ⟨hi, hret.1 ▸ hyeq, hret.2.symm⟩

theorem vec_push_eq_ok {α : Type _} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h
    subst h
    simp
  · simp at h

instance : DecidableEq SessionPhase := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

@[simp] theorem is_active_eq (p : SessionPhase) :
    helpers.is_active p = ok (isActivePhase p) := by
  cases p <;> simp [helpers.is_active, isActivePhase]

@[simp] theorem is_phase_starting_eq (p : SessionPhase) :
    helpers.is_phase_starting p = ok (decide (p = SessionPhase.Starting)) := by
  cases p <;> simp [helpers.is_phase_starting]

@[simp] theorem is_phase_running_eq (p : SessionPhase) :
    helpers.is_phase_running p = ok (decide (p = SessionPhase.Running)) := by
  cases p <;> simp [helpers.is_phase_running]

@[simp] theorem is_phase_waiting_eq (p : SessionPhase) :
    helpers.is_phase_waiting p = ok (decide (p = SessionPhase.Waiting)) := by
  cases p <;> simp [helpers.is_phase_waiting]

@[simp] theorem is_phase_holding_eq (p : SessionPhase) :
    helpers.is_phase_holding p = ok (decide (p = SessionPhase.Holding)) := by
  cases p <;> simp [helpers.is_phase_holding]

@[simp] theorem is_phase_closed_eq (p : SessionPhase) :
    helpers.is_phase_closed p = ok (decide (p = SessionPhase.Closed)) := by
  cases p <;> simp [helpers.is_phase_closed]

theorem digest_eq_spec (a b : Digest) :
    Digest.Insts.CoreCmpPartialEqDigest.eq a b = ok (digestEq a b) := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases b with
    | mk b0 b1 b2 b3 =>
      simp only [Digest.Insts.CoreCmpPartialEqDigest.eq, digestEq]
      split_ifs with h0 h1 h2
      · by_cases h3 : a3 = b3 <;> simp_all
      · simp_all
      · simp_all
      · simp_all

theorem digestEq_iff (a b : Digest) : digestEq a b = true ↔ a = b := by
  cases a
  cases b
  simp [digestEq]

theorem find_session_idx_spec (sessions : Slice Session) (sid : Std.U64) :
    helpers.find_session_idx sessions sid ⦃ res =>
      match res with
      | some idx =>
        ∃ h : idx.val < sessions.length,
          (sessions.val[idx.val]'h).session_id = sid ∧
          ∀ j (hj : j < idx.val), (sessions.val[j]'(Nat.lt_trans hj h)).session_id ≠ sid
      | none =>
        ∀ j (hj : j < sessions.length), (sessions.val[j]'hj).session_id ≠ sid ⦄ := by
  unfold helpers.find_session_idx helpers.find_session_idx_loop
  apply loop.spec_decr_nat
    (measure := fun i => sessions.length - i.val)
    (inv := fun i => ∃ hle : i.val ≤ sessions.length,
      ∀ j (hj : j < i.val), (sessions.val[j]'(Nat.lt_of_lt_of_le hj hle)).session_id ≠ sid)
  · intro i ⟨hle, hprev⟩
    unfold helpers.find_session_idx_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : i.val < sessions.length := by simpa using hlt
      apply spec_bind (Slice.index_usize_spec sessions i hlt')
      intro s hs
      split_ifs with heq
      · simp only [spec_ok]
        exact ⟨hlt', hs ▸ heq, fun j hj => hprev j hj⟩
      · have hadd : (i + 1#usize) ⦃ i2 => i2.val = i.val + 1 ⦄ := by
          have := sessions.length_ineq
          step
          assumption
        apply spec_bind hadd
        intro i2 hi2
        simp only [spec_ok]
        refine ⟨⟨by omega, fun j hj => ?_⟩, by omega⟩
        by_cases hjlt : j < i.val
        · exact hprev j hjlt
        · have hji : j = i.val := by omega
          subst hji
          exact hs ▸ heq
    · simp only [spec_ok]
      have hge : sessions.length ≤ i.val := by
        simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hlt
        exact hlt
      intro j hj
      exact hprev j (by omega)
  · exact ⟨Nat.zero_le _, fun j hj => by simp at hj⟩

theorem find_worker_idx_spec (workers : Slice WorkerEntry) (pid : Std.U64) (d : Digest) :
    helpers.find_worker_idx workers pid d ⦃ res =>
      match res with
      | some idx =>
        ∃ h : idx.val < workers.length,
          (workers.val[idx.val]'h).provider_id = pid ∧
          (workers.val[idx.val]'h).digest = d
      | none =>
        ∀ j (hj : j < workers.length),
          (workers.val[j]'hj).provider_id ≠ pid ∨ (workers.val[j]'hj).digest ≠ d ⦄ := by
  unfold helpers.find_worker_idx helpers.find_worker_idx_loop
  apply loop.spec_decr_nat
    (measure := fun i => workers.length - i.val)
    (inv := fun i => ∃ hle : i.val ≤ workers.length,
      ∀ j (hj : j < i.val),
        (workers.val[j]'(Nat.lt_of_lt_of_le hj hle)).provider_id ≠ pid ∨
        (workers.val[j]'(Nat.lt_of_lt_of_le hj hle)).digest ≠ d)
  · intro i ⟨hle, hprev⟩
    unfold helpers.find_worker_idx_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : i.val < workers.length := by simpa using hlt
      apply spec_bind (Slice.index_usize_spec workers i hlt')
      intro w hw
      have hadd : (i + 1#usize) ⦃ i2 => i2.val = i.val + 1 ⦄ := by
        have := workers.length_ineq
        step
        assumption
      split_ifs with hpid
      · rw [digest_eq_spec]
        simp only [bind_ok]
        split_ifs with hdeq
        · simp only [spec_ok]
          exact ⟨hlt', hw ▸ hpid, hw ▸ (digestEq_iff _ _).mp hdeq⟩
        · apply spec_bind hadd
          intro i2 hi2
          simp only [spec_ok]
          refine ⟨⟨by omega, fun j hj => ?_⟩, by omega⟩
          by_cases hjlt : j < i.val
          · exact hprev j hjlt
          · have hji : j = i.val := by omega
            subst hji
            right
            intro hcontra
            exact hdeq ((digestEq_iff _ _).mpr (hw ▸ hcontra))
      · apply spec_bind hadd
        intro i2 hi2
        simp only [spec_ok]
        refine ⟨⟨by omega, fun j hj => ?_⟩, by omega⟩
        by_cases hjlt : j < i.val
        · exact hprev j hjlt
        · have hji : j = i.val := by omega
          subst hji
          left
          exact hw ▸ hpid
    · simp only [spec_ok]
      have hge : workers.length ≤ i.val := by
        simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hlt
        exact hlt
      intro j hj
      exact hprev j (by omega)
  · exact ⟨Nat.zero_le _, fun j hj => by simp at hj⟩

theorem digest_exists_spec (workers : Slice WorkerEntry) (d : Digest) :
    helpers.digest_exists workers d ⦃ b =>
      b = true ↔ ∃ w ∈ workers.val, w.digest = d ⦄ := by
  unfold helpers.digest_exists helpers.digest_exists_loop
  apply loop.spec_decr_nat
    (measure := fun i => workers.length - i.val)
    (inv := fun i => ∃ hle : i.val ≤ workers.length,
      ∀ j (hj : j < i.val), (workers.val[j]'(Nat.lt_of_lt_of_le hj hle)).digest ≠ d)
  · intro i ⟨hle, hprev⟩
    unfold helpers.digest_exists_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : i.val < workers.length := by simpa using hlt
      apply spec_bind (Slice.index_usize_spec workers i hlt')
      intro w hw
      rw [digest_eq_spec]
      simp only [bind_ok]
      split_ifs with hdeq
      · simp only [spec_ok, true_iff]
        exact ⟨w, hw ▸ List.getElem_mem hlt', (digestEq_iff _ _).mp hdeq⟩
      · have hadd : (i + 1#usize) ⦃ i2 => i2.val = i.val + 1 ⦄ := by
          have := workers.length_ineq
          step
          assumption
        apply spec_bind hadd
        intro i2 hi2
        simp only [spec_ok]
        refine ⟨⟨by omega, fun j hj => ?_⟩, by omega⟩
        by_cases hjlt : j < i.val
        · exact hprev j hjlt
        · have hji : j = i.val := by omega
          subst hji
          intro hc
          exact hdeq ((digestEq_iff _ _).mpr (hw ▸ hc))
    · simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
      have hge : workers.val.length ≤ i.val := by
        simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, not_lt] at hlt
        exact hlt
      intro w hw hdw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      exact hprev j (by omega) hdw
  · exact ⟨Nat.zero_le _, fun j hj => by simp at hj⟩

end Proofs
