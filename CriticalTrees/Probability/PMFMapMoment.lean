module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Exact nonnegative first moments under a discrete map -/

@[expose] public section

open scoped ENNReal

namespace CriticalTrees.Probability

theorem pmf_map_apply_injective {α β : Type*} (p : PMF α) (f : α → β)
    (hf : Function.Injective f) (i : α) : p.map f (f i) = p i := by
  classical
  rw [PMF.map_apply, tsum_eq_single i]
  · simp
  · intro j hj
    rw [ite_eq_right]
    intro heq
    exact hj (hf heq.symm)

theorem tsum_nat_mul_pmf_map (p : PMF ℕ) (f : ℕ → ℕ) :
    (∑' k : ℕ, (k : ℝ≥0∞) * p.map f k) = ∑' i : ℕ, (f i : ℝ≥0∞) * p i := by
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  rw [ENNReal.tsum_comm]
  simp only [tsum_ite_eq]

end CriticalTrees.Probability
