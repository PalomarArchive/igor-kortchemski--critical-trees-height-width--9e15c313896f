module

public import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.Linarith

/-! # Left-endpoint sums with an explicit endpoint correction -/

@[expose] public section

namespace CriticalTrees.Probability

/-- Mathlib's right-endpoint comparison gives the exact correction for the
left-endpoint sum. This includes the empty sum at `n=0`. -/
theorem antitone_sum_range_le_integral_endpoint {h : ℝ → ℝ} (n : ℕ)
    (hh : AntitoneOn h (Set.Icc 0 (n : ℝ))) :
    (∑ i ∈ Finset.range n, h (i : ℝ)) ≤
      h 0 + (∫ x in (0 : ℝ)..(n : ℝ), h x) - h (n : ℝ) := by
  have hshift : (∑ i ∈ Finset.range n, h (i : ℝ)) + h (n : ℝ) =
      h 0 + ∑ i ∈ Finset.range n, h ((i + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ', add_comm, Nat.cast_zero]
  have hh' : AntitoneOn h (Set.Icc (0 : ℝ) (0 + (n : ℝ))) := by
    simpa only [zero_add] using hh
  have hright : (∑ i ∈ Finset.range n, h ((i + 1 : ℕ) : ℝ)) ≤
      ∫ x in (0 : ℝ)..(n : ℝ), h x := by
    simpa only [zero_add] using hh'.sum_le_integral
  linarith

/-- A nonnegative terminal value permits dropping the endpoint correction.
No nonnegativity assumption away from the terminal point is needed. -/
theorem antitone_sum_range_le_add_integral {h : ℝ → ℝ} (n : ℕ)
    (hh : AntitoneOn h (Set.Icc 0 (n : ℝ))) (hn : 0 ≤ h (n : ℝ)) :
    (∑ i ∈ Finset.range n, h (i : ℝ)) ≤
      h 0 + ∫ x in (0 : ℝ)..(n : ℝ), h x := by
  linarith [antitone_sum_range_le_integral_endpoint n hh]

end CriticalTrees.Probability
