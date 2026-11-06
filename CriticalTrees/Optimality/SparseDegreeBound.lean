module

public import CriticalTrees.Optimality.SparseRestriction
public import CriticalTrees.Optimality.SparseSizeGrowth
public import CriticalTrees.Optimality.SparseStageProbability

/-! # Actual maximal-degree bounds for the recursively constructed critical law -/

@[expose] public section

open Filter CriticalTrees.Probability
open scoped Topology

namespace CriticalTrees.Optimality

theorem sparseChainOf_maxDegree_bound (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) (k : ℕ) :
    let C := sparseChainOf f hf
    (Law.sizeLaw C.offspringLaw (sparseTreeSize C k)
      {t : PlaneTree | t.maxDegree < (C.stage (k + 1)).cutoff}).toReal ≤
      1 / ((C.stage (k + 1)).cutoff : ℝ) := by
  let C := sparseChainOf f hf
  let P := C.stage k
  let S := chosenSparseStep f hf P
  let n := (C.stage (k + 1)).cutoff
  let m := sparseTreeSize C k
  have hn : 3 ≤ n := S.n_ge_three
  have hsmall : S.q ^ (n - 1 : ℕ) < P.delta / (2 * (n : ℝ)) := S.power_small
  have h := sparse_stage_maxDegree_bound C.offspringLaw m n
    (sparseTreeSize_admissible C k) hn (sparseTreeSize_gt_cutoff C k)
    P.delta P.delta_pos (C.offspringLaw_next_toReal k) (C.restriction_support_witness k)
    (S.q ^ (n - 1 : ℕ)) (pow_nonneg S.q_pos.le _) hsmall
  have hr := S.ratio C.residual.toNNReal (C.residual_le_epsilon k)
  dsimp only at h
  rw [C.restricted_shifted_law k] at h
  exact h hr.1 hr.2

end CriticalTrees.Optimality
