module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A finite power decomposition for offspring generating functions -/

@[expose] public section

namespace CriticalTrees.Probability

theorem power_eq_base_sub_prefix (t : ℝ) (j : ℕ) :
    t ^ j = (if j = 0 then 1 else t) -
      (1 - t) * ∑ k ∈ Finset.range (j - 1), t ^ (k + 1) := by
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      rw [ih]
      ring

end CriticalTrees.Probability
