module

import CriticalTrees.Optimality.SparseConstruction
open CriticalTrees CriticalTrees.Optimality
open scoped NNReal ENNReal BigOperators
set_option pp.funBinderTypes true
-- Source 1417–1422: exact equality of the actual restricted shifted law.
#check (∀ (C : SparseChain) (k : ℕ)
  (hμ : ∃ j ∈ {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1}, j ∈ C.offspringLaw.support),
  (C.offspringLaw.filter {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1} hμ).map
    (fun j : ℕ => (j : ℤ) - 1) =
  unaryPerturbationLaw (C.stage k).vector (C.stage k).vector_zero_pos
    (1 - ∑' i, ENNReal.ofReal (C.mass i)).toNNReal)
#check (∀ (C : SparseChain) (k : ℕ),
  ((1 - ∑' i, ENNReal.ofReal (C.mass i)).toNNReal : ℝ) ≤ (C.stage k).epsilon)
#print SparseChain
#print SparsePrefix
#print SparseChain.offspringLaw
#print SparseChain.support
#print SparseChain.mass
#check @SparseChain.offspringLaw_critical
#check @SparseChain.offspringLaw_admissible
#check @sparseChainOf
#check @SparseStepData.ratio
#check @exists_sparse_step
#check @sparseTreeSize_strict_threshold
