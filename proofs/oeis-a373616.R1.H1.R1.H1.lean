import OMAReductions.R_oeis_a373616_R1_H1_R1

/-! The divisor-gap criterion for practical numbers.

* If `p` is practical and some divisor `d` exceeds `1 + S`, where `S` is the sum of the
  divisors below `d`, then `S + 1 < d ≤ p` would be a sum of distinct divisors, all of
  which must lie below `d`, so the sum is at most `S`. Contradiction.
* Conversely, a finite set of naturals in which every element is at most one more than
  the sum of the smaller elements represents every number up to its total (induction on
  the largest element), and `p` itself is among its divisors. -/

namespace OMA.P_oeis_a373616_R1_H1_R1_H1

open Finset

/-- Complete-sequence lemma: every number up to the total is a subset sum. -/
theorem complete (D : Finset ℕ) :
    (∀ d ∈ D, d ≤ (∑ a ∈ D.filter (· < d), a) + 1) →
      ∀ m ≤ ∑ a ∈ D, a, ∃ s ⊆ D, ∑ a ∈ s, a = m := by
  induction D using Finset.induction_on_max with
  | empty =>
    intro _ m hm
    exact ⟨∅, empty_subset _, by simp at hm ⊢; omega⟩
  | insert M D' hlt ih =>
    intro hD m hm
    have hM : M ∉ D' := fun h => lt_irrefl _ (hlt M h)
    have hfilt : (insert M D').filter (· < M) = D' := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hlt x hx⟩
    have hD' : ∀ d ∈ D', d ≤ (∑ a ∈ D'.filter (· < d), a) + 1 := by
      intro d hd
      have h1 := hD d (mem_insert_of_mem hd)
      have heq : (insert M D').filter (· < d) = D'.filter (· < d) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, h⟩
          · exact absurd (lt_trans h (hlt d hd)) (lt_irrefl _)
          · exact ⟨hx, h⟩
        · rintro ⟨hx, h⟩
          exact ⟨Or.inr hx, h⟩
      rwa [heq] at h1
    have hMb := hD M (mem_insert_self _ _)
    rw [hfilt] at hMb
    rw [sum_insert hM] at hm
    by_cases hm' : m ≤ ∑ a ∈ D', a
    · obtain ⟨s, hs, he⟩ := ih hD' m hm'
      exact ⟨s, hs.trans (subset_insert _ _), he⟩
    · obtain ⟨s, hs, he⟩ := ih hD' (m - M) (by omega)
      refine ⟨insert M s, insert_subset_insert _ hs, ?_⟩
      rw [sum_insert (fun h => hM (hs h))]
      omega

end OMA.P_oeis_a373616_R1_H1_R1_H1

open Finset in
theorem OMA.solution : OMA.R_oeis_a373616_R1_H1_R1.H1 := by
  intro p
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    intro d hd
    by_contra hcon
    push Not at hcon
    have hdp : d ≤ p := Nat.divisor_le hd
    obtain ⟨s, hs, he⟩ := hp.2 ((∑ a ∈ p.divisors.filter (· < d), a) + 1) (by omega)
    have hsub : s ⊆ p.divisors.filter (· < d) := by
      intro x hx
      refine mem_filter.mpr ⟨hs hx, ?_⟩
      by_contra hx'
      have hle : x ≤ ∑ b ∈ s, b := single_le_sum (fun b _ => Nat.zero_le b) hx
      omega
    have hle : ∑ b ∈ s, b ≤ ∑ a ∈ p.divisors.filter (· < d), a := sum_le_sum_of_subset hsub
    omega
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun m hm => ?_⟩
    have hself : p ≤ ∑ a ∈ p.divisors, a :=
      single_le_sum (fun b _ => Nat.zero_le b) (Nat.mem_divisors_self p hp.ne')
    exact OMA.P_oeis_a373616_R1_H1_R1_H1.complete p.divisors h m (by omega)
