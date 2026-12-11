import Proofs.PacingProofs

namespace Proofs

open Aeneas Aeneas.Std Result WP virtuoso_policy Properties

theorem vec_index_ok_of_lt {α : Type _} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]'hi) := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxeq⟩ := spec_exists_ok (alloc.vec.Vec.index_usize_spec v i hi)
  rwa [hxeq] at hx

theorem vec_index_mut_ok_of_lt {α : Type _} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val]'hi, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, back⟩, hx, hxeq, hbeq⟩ := spec_exists_ok (alloc.vec.Vec.index_mut_usize_spec v i hi)
  rwa [hxeq, hbeq] at hx

theorem proof_functional_core_transitions : Prop_FunctionalCoreTransitions := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st pid art ram fuel d hwf hpid hart hram hfuel hramle hfuelle hlen hcnt hnodup
    change ∃ st', ops.deploy_worker st pid d art ram fuel =
      ok (PolicyEffect.WorkerDeployed pid d, st') ∧ hasWorker st' pid d = true
    unfold ops.deploy_worker; dsimp only
    have hp0 : ¬(pid = 0#u64) := fun h => by subst h; simp at hpid
    have ha0 : ¬(art = 0#u64) := fun h => by subst h; simp at hart
    have hr0 : ¬(ram = 0#u64) := fun h => by subst h; simp at hram
    have hf0 : ¬(fuel = 0#u64) := fun h => by subst h; simp at hfuel
    have hrl : ¬(ram > st.cfg.max_total_ram_mb) := by
      simp only [gt_iff_lt, UScalar.lt_equiv, not_lt]; exact hramle
    have hfl : ¬(fuel > st.cfg.max_turn_fuel) := by
      simp only [gt_iff_lt, UScalar.lt_equiv, not_lt]; exact hfuelle
    rw [ite_false_of hp0, ite_false_of ha0, ite_false_of hr0, ite_false_of hf0, ite_false_of hrl, ite_false_of hfl]
    obtain ⟨b, hb, hbpost⟩ := spec_exists_ok (digest_exists_spec (alloc.vec.Vec.deref st.workers) d)
    have hbf : b = false := by
      cases hbc : b with
      | false => rfl
      | true =>
        rw [hbc] at hbpost
        obtain ⟨w, hw, hdw⟩ := hbpost.mp rfl
        simp only [alloc.vec.Vec.deref, Slice.from_val] at hw
        exact (hnodup w hw hdw).elim
    subst hbf
    rw [hb]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift]
    have hcap : ¬(alloc.vec.Vec.len st.workers ≥ UScalar.cast .Usize st.cfg.max_total_workers) := by
      simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length,
        u32_cast_usize_val, not_le]
      exact hlen
    rw [ite_false_of hcap]
    obtain ⟨c, hc, hcpost⟩ := spec_exists_ok (provider_worker_count_spec (alloc.vec.Vec.deref st.workers) pid)
    rw [hc]; simp only [bind_ok]
    have hq : ¬(c ≥ UScalar.cast .Usize st.cfg.max_workers_per_provider) := by
      simp only [ge_iff_le, UScalar.le_equiv, u32_cast_usize_val, not_le]
      simp only [alloc.vec.Vec.deref, Slice.from_val] at hcpost
      unfold providerWorkerCount at hcnt
      omega
    rw [ite_false_of hq]
    have hmax : st.workers.val.length < Usize.max := by
      have h1 := st.cfg.max_total_workers.hBounds
      have h2 : U32.max ≤ Usize.max := by scalar_tac
      simp only [U32.max, U32.numBits] at *
      omega
    obtain ⟨v, hv, hvval⟩ := spec_exists_ok (alloc.vec.Vec.push_spec st.workers
      { provider_id := pid, digest := d, artifact_bytes := art, max_ram_mb := ram, max_turn_fuel := fuel } hmax)
    rw [hv]; simp only [bind_ok]
    refine ⟨{ st with workers := v }, rfl, ?_⟩
    unfold hasWorker
    rw [hvval, List.any_append]
    simp [(digestEq_iff d d).mpr rfl]
  · intro st conn sid now s hwf hfind hph hinit hfail hown hrel
    obtain ⟨idx, hi, hidx, hseq⟩ := find_session_idx_of_findSession hwf hfind
    change ∃ st' s', ops.open_release_timer st sid now =
      ok (PolicyEffect.EmitOpenAck conn sid, st') ∧ findSession st' sid = some s' ∧ s'.phase = SessionPhase.Ready
    unfold ops.open_release_timer; dsimp only
    rw [hidx]; simp only [bind_ok]
    rw [vec_index_ok_of_lt st.sessions idx hi, hseq]; simp only [bind_ok, is_phase_starting_eq, hph]
    simp only [decide_true, ↓reduceIte, hinit, hfail, Bool.false_eq_true]
    have hnotlt : ¬(now < s.open_release_ms) := by
      simp only [UScalar.lt_equiv, not_lt]; exact hrel
    rw [ite_false_of hnotlt, vec_index_mut_ok_of_lt st.sessions idx hi]
    simp only [bind_ok, hown]
    set s' : Session := { st.sessions.val[idx.val]'hi with phase := SessionPhase.Ready }
    refine ⟨{ st with sessions := st.sessions.set idx s' }, s', rfl, ?_, rfl⟩
    have hsid : (st.sessions.val[idx.val]'hi).session_id = sid := by
      have hp := List.find?_some hfind
      rw [hseq]; simpa using hp
    rw [← hsid]
    apply findSession_set_eq hwf hi
    rfl
  · intro st conn sid now s hwf hfind hph hown hpt hrel
    obtain ⟨idx, hi, hidx, hseq⟩ := find_session_idx_of_findSession hwf hfind
    change ∃ st' s', actions.turn_release_timer st sid now =
      ok (PolicyEffect.EmitReply conn sid s.pending_reply, st') ∧ findSession st' sid = some s' ∧ s'.phase = SessionPhase.Ready
    unfold actions.turn_release_timer; dsimp only
    rw [hidx]; simp only [bind_ok]
    rw [vec_index_ok_of_lt st.sessions idx hi, hseq]; simp only [bind_ok, is_phase_holding_eq, hph]
    simp only [decide_true, ↓reduceIte]
    have hnotlt : ¬(now < s.turn_release_ms) := by
      simp only [UScalar.lt_equiv, not_lt]; exact hrel
    rw [ite_false_of hnotlt, hpt, vec_index_mut_ok_of_lt st.sessions idx hi]
    simp only [bind_ok, hseq, hown, core.mem.replace]
    set s' : Session := { s with
      phase := SessionPhase.Ready, active_invocation := 0#u64, active_job := 0#u64,
      pending_reply := alloc.vec.Vec.new Std.U8 }
    refine ⟨{ st with sessions := st.sessions.set idx s' }, s', rfl, ?_, rfl⟩
    have hsid : (st.sessions.val[idx.val]'hi).session_id = sid := by
      have hp := List.find?_some hfind
      rw [hseq]; simpa using hp
    have hsid' : s'.session_id = (st.sessions.val[idx.val]'hi).session_id := by
      simp [s', hseq]
    rw [← hsid]
    exact findSession_set_eq hwf hi hsid' _ _ _
  · intro st sid s hwf hfind hne
    obtain ⟨idx, hi, hidx, hseq⟩ := find_session_idx_of_findSession hwf hfind
    change ∃ st' s', actions.force_close_session st sid =
      ok (PolicyEffect.KillExecutor sid, st') ∧ findSession st' sid = some s' ∧ s'.phase = SessionPhase.Closed
    unfold actions.force_close_session; dsimp only
    rw [hidx]; simp only [bind_ok]
    rw [vec_index_ok_of_lt st.sessions idx hi, hseq]; simp only [bind_ok, is_phase_closed_eq]
    have hnotcl : ¬(decide (s.phase = SessionPhase.Closed) = true) := by simpa using hne
    rw [ite_false_of hnotcl]
    have hcl : actions.close_at st idx = ok { st with
        sessions := st.sessions.set idx (closedSession (st.sessions.val[idx.val]'hi)) } := by
      unfold actions.close_at
      rw [vec_index_mut_ok_of_lt st.sessions idx hi]
      simp only [bind_ok]
      rfl
    rw [hcl]; simp only [bind_ok]
    set s' : Session := closedSession (st.sessions.val[idx.val]'hi)
    refine ⟨{ st with sessions := st.sessions.set idx s' }, s', rfl, ?_, rfl⟩
    have hsid : (st.sessions.val[idx.val]'hi).session_id = sid := by
      have hp := List.find?_some hfind
      rw [hseq]; simpa using hp
    rw [← hsid]
    apply findSession_set_eq hwf hi
    simp [s', closedSession]

end Proofs
