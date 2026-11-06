module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Interchanging nonnegative discrete tails with finite prefixes -/

@[expose] public section

open scoped ENNReal

namespace CriticalTrees.Probability

theorem weighted_excess_tail_sum (f g : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, (∑' j : ℕ, if k + 2 ≤ j then f j else 0) * g k) =
      ∑' j : ℕ, f j * ∑ k ∈ Finset.range (j - 1), g k := by
  classical
  simp_rw [← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro j
  rw [tsum_eq_sum (s := Finset.range (j - 1)) (fun k hk => by
    have hnot : ¬ k + 2 ≤ j := by
      have := Finset.mem_range.not.mp hk
      omega
    simp only [hnot, ite_false])]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k + 2 ≤ j := by have := Finset.mem_range.mp hk; omega
  simp only [hle, ite_true]

theorem excess_tail_sum (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑' j : ℕ, if k + 2 ≤ j then f j else 0) =
      ∑' j : ℕ, ((j - 1 : ℕ) : ℝ≥0∞) * f j := by
  simpa only [mul_one, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_comm] using weighted_excess_tail_sum f (fun _ => 1)

end CriticalTrees.Probability
