import Proofs.CountHelpers

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem list_find?_eq_some_of_unique {α : Type _} (l : List α) (p : α → Bool)
    (i : Nat) (hi : i < l.length) (hp : p (l[i]'hi) = true)
    (huniq : ∀ j (hj : j < l.length), p (l[j]'hj) = true → j = i) :
    l.find? p = some (l[i]'hi) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      simp [List.find?, hp]
    | succ k =>
      have ha : p a = false := by
        cases hpa : p a with
        | false => rfl
        | true =>
          have := huniq 0 (by simp) (by simpa using hpa)
          omega
      simp only [List.find?, ha]
      exact ih k (by simpa using hi) (by simpa using hp) (fun j hj hpj => by
        have := huniq (j + 1) (by simpa using hj) (by simpa using hpj)
        omega)

theorem findSession_eq_some_of_idx {st : PolicyState} (hwf : WellFormed st)
    {i : Nat} (hi : i < st.sessions.val.length) :
    findSession st (st.sessions.val[i]'hi).session_id = some (st.sessions.val[i]'hi) := by
  unfold findSession
  apply list_find?_eq_some_of_unique st.sessions.val _ i hi (by simp)
  intro j hj hpj
  exact hwf.2.2.2.2.2.2.2.2.2.2 j i hj hi (by simpa using hpj)

theorem findSession_eq_none_of_forall {st : PolicyState} {sid : Std.U64}
    (h : ∀ j (hj : j < st.sessions.val.length), (st.sessions.val[j]'hj).session_id ≠ sid) :
    findSession st sid = none := by
  unfold findSession
  rw [List.find?_eq_none]
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  simp [h j hj]

theorem findSession_idx_unique {st : PolicyState} (hwf : WellFormed st)
    {sid : Std.U64} {s : Session} (hfind : findSession st sid = some s)
    {i : Nat} (hi : i < st.sessions.val.length)
    (hsid : (st.sessions.val[i]'hi).session_id = sid) :
    st.sessions.val[i]'hi = s := by
  have h1 := findSession_eq_some_of_idx hwf hi
  rw [hsid, hfind] at h1
  exact (Option.some.inj h1).symm

theorem find_session_idx_of_findSession {st : PolicyState} (hwf : WellFormed st)
    {sid : Std.U64} {s : Session} (hfind : findSession st sid = some s) :
    ∃ (idx : Std.Usize) (hi : idx.val < st.sessions.val.length),
      helpers.find_session_idx (alloc.vec.Vec.deref st.sessions) sid = ok (some idx) ∧
      st.sessions.val[idx.val]'hi = s := by
  obtain ⟨res, hres, hpost⟩ := spec_exists_ok (find_session_idx_spec (alloc.vec.Vec.deref st.sessions) sid)
  cases res with
  | none =>
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hpost
    have hnone := findSession_eq_none_of_forall (st := st) (sid := sid) hpost
    rw [hnone] at hfind
    cases hfind
  | some idx =>
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at hpost
    obtain ⟨hi, hsid, _⟩ := hpost
    exact ⟨idx, hi, hres, findSession_idx_unique hwf hfind hi hsid⟩

theorem list_find?_set_same_key {α : Type _} (l : List α) (p : α → Bool)
    (i : Nat) (hi : i < l.length) (x : α)
    (hpx : p x = p (l[i]'hi))
    (huniq : ∀ j (hj : j < l.length), p (l[j]'hj) = true → j = i)
    (hp : p (l[i]'hi) = true) :
    (l.set i x).find? p = some x := by
  have hi' : i < (l.set i x).length := by simpa using hi
  have hget : (l.set i x)[i]'hi' = x := List.getElem_set_self hi'
  have hres := list_find?_eq_some_of_unique (l.set i x) p i hi' (by rw [hget, hpx, hp]) (by
    intro j hj hpj
    by_cases hji : j = i
    · exact hji
    · have hj' : j < l.length := by simpa using hj
      rw [List.getElem_set_ne (Ne.symm hji)] at hpj
      exact huniq j hj' hpj)
  rwa [hget] at hres

theorem list_find?_set_other_key {α : Type _} (l : List α) (p : α → Bool)
    (i : Nat) (x : α)
    (hpi : ∀ hi : i < l.length, p (l[i]'hi) = false)
    (hpx : p x = false) :
    (l.set i x).find? p = l.find? p := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero =>
      have ha : p a = false := hpi (by simp)
      simp [List.set, List.find?, ha, hpx]
    | succ k =>
      simp only [List.set, List.find?]
      cases hpa : p a with
      | true => rfl
      | false =>
        exact ih k (fun hk => hpi (Nat.succ_lt_succ hk))

theorem findSession_set_eq {st : PolicyState} (hwf : WellFormed st)
    {idx : Std.Usize} (hi : idx.val < st.sessions.val.length) {s' : Session}
    (hsid : s'.session_id = (st.sessions.val[idx.val]'hi).session_id)
    (nsid ninv njid : Std.U64) :
    findSession { st with
      sessions := st.sessions.set idx s',
      next_session_id := nsid, next_invocation_id := ninv, next_job_id := njid }
      (st.sessions.val[idx.val]'hi).session_id = some s' := by
  unfold findSession
  simp only [alloc.vec.Vec.set_val_eq]
  apply list_find?_set_same_key st.sessions.val _ idx.val hi s'
    (by simp [hsid]) (fun j hj hpj => hwf.2.2.2.2.2.2.2.2.2.2 j idx.val hj hi (by simpa using hpj))
    (by simp)

theorem findSession_set_ne {st : PolicyState}
    {idx : Std.Usize} (hi : idx.val < st.sessions.val.length) {s' : Session}
    (hsid : s'.session_id = (st.sessions.val[idx.val]'hi).session_id)
    {sid : Std.U64} (hne : sid ≠ (st.sessions.val[idx.val]'hi).session_id)
    (nsid ninv njid : Std.U64) :
    findSession { st with
      sessions := st.sessions.set idx s',
      next_session_id := nsid, next_invocation_id := ninv, next_job_id := njid } sid =
    findSession st sid := by
  unfold findSession
  simp only [alloc.vec.Vec.set_val_eq]
  apply list_find?_set_other_key st.sessions.val _ idx.val s'
  · intro hi'
    simp [Ne.symm hne]
  · simp [hsid, Ne.symm hne]

theorem list_find?_append_of_not_mem {α : Type _} (l : List α) (x : α) (p : α → Bool)
    (hpx : p x = false) :
    (l ++ [x]).find? p = l.find? p := by
  induction l with
  | nil => simp [List.find?, hpx]
  | cons a t ih =>
    simp only [List.cons_append, List.find?]
    cases p a <;> simp [ih]

theorem foldl_add_shift {α : Type _} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem list_filter_len_set_le {α : Type _} (l : List α) (p : α → Bool) (i : Nat) (x : α)
    (hmono : ∀ hi : i < l.length, p x = true → p (l[i]'hi) = true) :
    ((l.set i x).filter p).length ≤ (l.filter p).length := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set, List.filter_cons]
      have hm := hmono (by simp)
      cases hpx : p x <;> cases hpa : p a <;> simp_all
    | succ k =>
      simp only [List.set, List.filter_cons]
      have hrec := ih k (fun hk => hmono (Nat.succ_lt_succ hk))
      cases p a <;> simp <;> omega

theorem list_filter_foldl_set_le {α : Type _} (l : List α) (p : α → Bool) (f : α → Nat)
    (i : Nat) (x : α)
    (hmono : ∀ hi : i < l.length, p x = true → p (l[i]'hi) = true)
    (hval : ∀ hi : i < l.length, f x = f (l[i]'hi)) :
    ((l.set i x).filter p).foldl (fun acc y => acc + f y) 0 ≤
    (l.filter p).foldl (fun acc y => acc + f y) 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set, List.filter_cons]
      have hm := hmono (by simp)
      have hv : f x = f a := hval (by simp)
      cases hpx : p x <;> cases hpa : p a
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift (List.filter p t) f (f a)]
        omega
      · exfalso; have := hm hpx; simp_all
      · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add, hv]
        exact Nat.le_refl _
    | succ k =>
      simp only [List.set, List.filter_cons]
      have hrec := ih k (fun hk => hmono (Nat.succ_lt_succ hk)) (fun hk => hval (Nat.succ_lt_succ hk))
      cases hpa : p a
      · simp [hrec]
      · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift (List.filter p (t.set k x)) f (f a),
          foldl_add_shift (List.filter p t) f (f a)]
        omega

theorem wellFormed_of_set_session {st : PolicyState} (hwf : WellFormed st)
    {idx : Std.Usize} (hi : idx.val < st.sessions.val.length) {s' : Session}
    (himm : sessionImmutableEq (st.sessions.val[idx.val]'hi) s')
    (hact : isActivePhase s'.phase = true → isActivePhase (st.sessions.val[idx.val]'hi).phase = true)
    (htok : s'.tokens_used.val ≤ s'.token_budget.val)
    (hbuf : s'.state_buf.val.length ≤ st.cfg.max_state_bytes.val)
    (hcls : s'.phase = SessionPhase.Closed → s'.active_invocation.val = 0 ∧ s'.active_job.val = 0)
    {nsid ninv njid : Std.U64} (hnsid : st.next_session_id.val ≤ nsid.val) :
    WellFormed { st with
      sessions := st.sessions.set idx s',
      next_session_id := nsid, next_invocation_id := ninv, next_job_id := njid } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hwf
  have hold := h10 (st.sessions.val[idx.val]'hi) (List.getElem_mem hi)
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_⟩
  · unfold activeSessionCount
    simp only [alloc.vec.Vec.set_val_eq]
    exact Nat.le_trans (list_filter_len_set_le _ _ idx.val s' (fun _ h => hact h)) h7
  · unfold totalReservedRam
    simp only [alloc.vec.Vec.set_val_eq]
    exact Nat.le_trans (list_filter_foldl_set_le _ _ _ idx.val s' (fun _ h => hact h)
      (fun _ => congrArg UScalar.val himm.2.2.2.2.2.2.1.symm)) h8
  · intro core hcore
    unfold coreReservedRate
    simp only [alloc.vec.Vec.set_val_eq]
    have hle := list_filter_foldl_set_le st.sessions.val
      (fun s => isActivePhase s.phase && s.assigned_core == core)
      (fun s => s.reserved_rate.val) idx.val s'
      (fun _ h => by
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨hact h.1, himm.2.2.2.2.1 ▸ h.2⟩)
      (fun _ => congrArg UScalar.val himm.2.2.2.2.2.1.symm)
    exact Nat.le_trans hle (h9 core hcore)
  · intro s hs
    simp only [alloc.vec.Vec.set_val_eq] at hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    by_cases hji : j = idx.val
    · subst hji
      rw [List.getElem_set_self hj]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, htok, hbuf, hcls⟩
      · rw [← himm.1]; exact hold.1
      · rw [← himm.1]; exact Nat.lt_of_lt_of_le hold.2.1 hnsid
      · rw [← himm.2.1]; exact hold.2.2.1
      · rw [← himm.2.2.2.2.1]; exact hold.2.2.2.1
      · rw [← himm.2.2.2.2.2.1]; exact hold.2.2.2.2.1
      · rw [← himm.2.2.2.2.2.1]; exact hold.2.2.2.2.2.1
    · have hj' : j < st.sessions.val.length := by simpa using hj
      rw [List.getElem_set_ne (Ne.symm hji)]
      have hm := h10 (st.sessions.val[j]'hj') (List.getElem_mem hj')
      exact ⟨hm.1, Nat.lt_of_lt_of_le hm.2.1 hnsid, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
        hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
  · intro i j hi' hj' heq
    simp only [alloc.vec.Vec.set_val_eq] at hi' hj' heq
    have hi0 : i < st.sessions.val.length := by simpa using hi'
    have hj0 : j < st.sessions.val.length := by simpa using hj'
    have hsi : ((st.sessions.val.set idx.val s')[i]'hi').session_id =
        (st.sessions.val[i]'hi0).session_id := by
      by_cases h : i = idx.val
      · subst h; rw [List.getElem_set_self hi']; exact himm.1.symm
      · rw [List.getElem_set_ne (Ne.symm h)]
    have hsj : ((st.sessions.val.set idx.val s')[j]'hj').session_id =
        (st.sessions.val[j]'hj0).session_id := by
      by_cases h : j = idx.val
      · subst h; rw [List.getElem_set_self hj']; exact himm.1.symm
      · rw [List.getElem_set_ne (Ne.symm h)]
    rw [hsi, hsj] at heq
    exact h11 i j hi0 hj0 heq

end Proofs
