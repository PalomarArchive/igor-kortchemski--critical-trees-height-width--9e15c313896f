module

public import CriticalTrees.LocallyFinite.WalkLaw
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite iid walk prefixes and complementary coordinates -/

@[expose] public section
open scoped BigOperators
namespace CriticalTrees.Walk

/-- The coordinate set in a prefix, including the empty and full prefix. -/
def prefixIndices (n m : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < m)

theorem sum_take_stepWord {n : ℕ} (ω : Fin n → ℕ) (m : ℕ) :
    ((stepWord ω).take m).sum = ∑ i ∈ prefixIndices n m, ((ω i : ℤ) - 1) := by
  exact List.sum_take_ofFn (fun i => (ω i : ℤ) - 1) m

/-- The source cumulative prefix equals offspring total minus the number of
processed coordinates, with all signs and endpoints explicit. -/
theorem sum_take_stepWord_real {n : ℕ} (ω : Fin n → ℕ) (m : ℕ) :
    ((((stepWord ω).take m).sum : ℤ) : ℝ) =
      (∑ i ∈ prefixIndices n m, (ω i : ℝ)) - (prefixIndices n m).card := by
  rw [sum_take_stepWord]
  simp only [Int.cast_sum, Int.cast_sub, Int.cast_natCast,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A bridge has total offspring count exactly one less than its length. -/
theorem sum_offspring_real_of_bridge {n : ℕ} {ω : Fin n → ℕ}
    (h : ω ∈ countBridges n) : (∑ i : Fin n, (ω i : ℝ)) = (n : ℝ) - 1 := by
  have hh : (∑ i : Fin n, ω i) + 1 = n := h
  have hr := congrArg (fun k : ℕ => (k : ℝ)) hh
  push_cast at hr
  linarith

end CriticalTrees.Walk
