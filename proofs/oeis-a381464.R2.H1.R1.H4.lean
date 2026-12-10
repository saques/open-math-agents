import OMAReductions.R_oeis_a381464_R2_H1_R1

/-! The concrete values `a 3 = 6` and `a 12 = 132`, by running the algorithm for the
first eleven steps. Every free choice in this range takes `t = 1`, since position `k + 1`
is still unassigned. -/

namespace OMA.P_oeis_a381464_R2_H1_R1_H4

open OMA.S_oeis_a381464 Function

theorem sInf_one (v : ℕ → ℕ) (k : ℕ) (h1 : v (k + 1) = 0) :
    sInf {t : ℕ | 1 ≤ t ∧ v (k + t) = 0} = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨le_rfl, h1⟩
  · exact le_csInf ⟨1, le_rfl, h1⟩ (fun t ht => ht.1)

theorem step_free (v : ℕ → ℕ) (k : ℕ) (h0 : v k = 0) (h1 : v (k + 1) = 0) :
    step v k = update (update v k (k + 1)) (k + 1) (k * (k + 1)) := by
  have hf : fill v k = update v k (k + 1) := by
    unfold fill
    rw [if_pos h0, sInf_one v k h1]
  unfold step
  rw [hf]
  simp

theorem step_forced (v : ℕ → ℕ) (k : ℕ) (h : v k ≠ 0) :
    step v k = update v (v k) (k * v k) := by
  have hf : fill v k = v := by
    unfold fill
    rw [if_neg h]
  unfold step
  rw [hf]

theorem st0 (i : ℕ) : st 0 i = if i = 1 then 1 else 0 := rfl

theorem e1 : st 1 = update (update (st 0) 2 3) 3 6 := by
  rw [show st 1 = step (st 0) 2 from rfl, step_free _ _ (by simp [st0]) (by simp [st0])]
theorem e2 : st 2 = update (st 1) 6 18 := by
  rw [show st 2 = step (st 1) 3 from rfl, step_forced _ _ (by simp [e1, update_apply, st0])]
  simp [e1, update_apply, st0]
theorem e3 : st 3 = update (update (st 2) 4 5) 5 20 := by
  rw [show st 3 = step (st 2) 4 from rfl,
    step_free _ _ (by simp [e2, e1, update_apply, st0]) (by simp [e2, e1, update_apply, st0])]
theorem e4 : st 4 = update (st 3) 20 100 := by
  rw [show st 4 = step (st 3) 5 from rfl,
    step_forced _ _ (by simp [e3, e2, e1, update_apply, st0])]
  simp [e3, e2, e1, update_apply, st0]
theorem e5 : st 5 = update (st 4) 18 108 := by
  rw [show st 5 = step (st 4) 6 from rfl,
    step_forced _ _ (by simp [e4, e3, e2, e1, update_apply, st0])]
  simp [e4, e3, e2, e1, update_apply, st0]
theorem e6 : st 6 = update (update (st 5) 7 8) 8 56 := by
  rw [show st 6 = step (st 5) 7 from rfl,
    step_free _ _ (by simp [e5, e4, e3, e2, e1, update_apply, st0])
      (by simp [e5, e4, e3, e2, e1, update_apply, st0])]
theorem e7 : st 7 = update (st 6) 56 448 := by
  rw [show st 7 = step (st 6) 8 from rfl,
    step_forced _ _ (by simp [e6, e5, e4, e3, e2, e1, update_apply, st0])]
  simp [e6, e5, e4, e3, e2, e1, update_apply, st0]
theorem e8 : st 8 = update (update (st 7) 9 10) 10 90 := by
  rw [show st 8 = step (st 7) 9 from rfl,
    step_free _ _ (by simp [e7, e6, e5, e4, e3, e2, e1, update_apply, st0])
      (by simp [e7, e6, e5, e4, e3, e2, e1, update_apply, st0])]
theorem e9 : st 9 = update (st 8) 90 900 := by
  rw [show st 9 = step (st 8) 10 from rfl,
    step_forced _ _ (by simp [e8, e7, e6, e5, e4, e3, e2, e1, update_apply, st0])]
  simp [e8, e7, e6, e5, e4, e3, e2, e1, update_apply, st0]
theorem e10 : st 10 = update (update (st 9) 11 12) 12 132 := by
  rw [show st 10 = step (st 9) 11 from rfl,
    step_free _ _ (by simp [e9, e8, e7, e6, e5, e4, e3, e2, e1, update_apply, st0])
      (by simp [e9, e8, e7, e6, e5, e4, e3, e2, e1, update_apply, st0])]
theorem e11 : st 11 = update (st 10) 132 1584 := by
  rw [show st 11 = step (st 10) 12 from rfl,
    step_forced _ _ (by simp [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, update_apply, st0])]
  simp [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, update_apply, st0]

theorem a3 : a 3 = 6 := by
  show st 2 3 = 6
  simp [e2, e1, update_apply, st0]

theorem a12 : a 12 = 132 := by
  show st 11 12 = 132
  simp [e11, e10, update_apply]

end OMA.P_oeis_a381464_R2_H1_R1_H4

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1.H4 := by
  refine ⟨?_, ?_⟩
  · rw [OMA.P_oeis_a381464_R2_H1_R1_H4.a3]; decide
  · rw [OMA.P_oeis_a381464_R2_H1_R1_H4.a12]; decide
