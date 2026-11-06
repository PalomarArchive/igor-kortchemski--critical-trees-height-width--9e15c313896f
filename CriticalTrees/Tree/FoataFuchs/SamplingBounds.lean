module

public import CriticalTrees.Tree.FoataFuchs.SamplingGood

/-! # The source lower bound for a good position -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- All degree mass not assigned to an unseen low-degree label is either
high-degree mass or belongs to one of at most `p.length` observed labels. -/
theorem degree_mass_le_good_high_seen (d : Fin n → ℕ) (K : ℕ) (p : List (Fin n)) :
    (∑ i, d i) ≤ (∑ i ∈ goodLabels d K p, d i) +
      (∑ i, if K < d i then d i else 0) + K * p.length := by
  have hpoint (i : Fin n) : d i ≤
      (if d i ≤ K ∧ i ∉ p then d i else 0) +
      (if K < d i then d i else 0) + (if i ∈ p then K else 0) := by
    by_cases hlow : d i ≤ K
    · have hhigh : ¬ K < d i := by omega
      by_cases hmem : i ∈ p <;> simp [hlow, hhigh, hmem]
    · have hhigh : K < d i := by omega
      by_cases hmem : i ∈ p <;> simp [hlow, hhigh, hmem]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => hpoint i)
  have hseen : (∑ i : Fin n, if i ∈ p then K else 0) = p.toFinset.card * K := by
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (fun i : Fin n => i ∈ p) = p.toFinset := by
      ext i; simp
    rw [heq]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hseen] at hsum
  have hcard : p.toFinset.card ≤ p.length := List.toFinset_card_le p
  have hlast : p.toFinset.card * K ≤ K * p.length := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right K hcard
  apply hsum.trans
  simpa [goodLabels, Finset.sum_filter] using
    (Nat.add_le_add_left hlast
      ((∑ i : Fin n, if d i ≤ K ∧ i ∉ p then d i else 0) +
        ∑ i : Fin n, if K < d i then d i else 0))

end CriticalTrees.FoataFuchs
