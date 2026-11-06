module

public import CriticalTrees.Optimality.SparseAtoms

/-! # The final unary residual fits every finite-prefix mass budget -/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace CriticalTrees.Optimality.SparseChain

theorem residual_le_one (C : SparseChain) : C.residual ≤ 1 := tsub_le_self

theorem residual_ne_top (C : SparseChain) : C.residual ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top C.residual_le_one

theorem residual_toNNReal_coe (C : SparseChain) :
    (C.residual.toNNReal : ℝ≥0∞) = C.residual := ENNReal.coe_toNNReal C.residual_ne_top

theorem residual_le_epsilon (C : SparseChain) (k : ℕ) :
    (C.residual.toNNReal : ℝ) ≤ (C.stage k).epsilon := by
  obtain ⟨hsum, _, _, _⟩ := sparse_mass_limits C.support C.mass C.mass_nonneg
    C.mass_sum_le_one C.moment_sum_le_mass C.tendsto_mass_deficit
  have hpartial : sparseMass (C.stage k).weights ≤ ∑' i, C.mass i := by
    rw [← C.mass_sum]
    exact hsum.sum_le_tsum _ (fun i _ => C.mass_nonneg i)
  change C.residual.toReal ≤ _
  rw [residual, ENNReal.toReal_sub_of_le C.mass_moment_limits.2 ENNReal.one_ne_top]
  rw [← ENNReal.ofReal_tsum_of_nonneg C.mass_nonneg hsum,
    ENNReal.toReal_ofReal (tsum_nonneg C.mass_nonneg)]
  simp only [ENNReal.toReal_one, SparsePrefix.epsilon]
  linarith

end CriticalTrees.Optimality.SparseChain
