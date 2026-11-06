module

public import CriticalTrees.Optimality.SparseChainLaw
public import CriticalTrees.Optimality.SparseStep

/-! # Recursive sparse critical laws for an arbitrary divergent function -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Optimality

noncomputable def chosenSparseStep (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (P : SparsePrefix) : SparseStepData P f 0 :=
  Classical.choice (exists_sparse_step P f hf 0)

noncomputable def sparseChainOf (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) : SparseChain :=
  SparseChain.ofSelector fun P =>
    ⟨(chosenSparseStep f hf P).n, (chosenSparseStep f hf P).cutoff_lt,
      (chosenSparseStep f hf P).budget⟩

theorem sparseChainOf_next_cutoff (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) (k : ℕ) :
    ((sparseChainOf f hf).stage (k + 1)).cutoff =
      (chosenSparseStep f hf ((sparseChainOf f hf).stage k)).n := rfl

noncomputable def sparseTreeSize (C : SparseChain) (k : ℕ) : ℕ :=
  sparseCeilSize (C.stage k).delta (C.stage (k + 1)).cutoff

theorem sparseTreeSize_gt_cutoff (C : SparseChain) (k : ℕ) :
    (C.stage (k + 1)).cutoff < sparseTreeSize C k :=
  (sparseCeil_bounds (C.stage k).delta_pos (C.stage k).delta_lt_one
    (by have := (C.stage (k + 1)).cutoff_ge_two; omega)).1

theorem sparseTreeSize_admissible (C : SparseChain) (k : ℕ) :
    Law.Admissible C.offspringLaw (sparseTreeSize C k) :=
  C.offspringLaw_admissible _ (Nat.zero_le _ |>.trans_lt (sparseTreeSize_gt_cutoff C k))

theorem sparseTreeSize_strict_threshold (f : ℕ → ℝ)
    (hf : Tendsto f atTop atTop) (k : ℕ) :
    (sparseTreeSize (sparseChainOf f hf) k : ℝ) /
      f (sparseTreeSize (sparseChainOf f hf) k) <
      (((sparseChainOf f hf).stage (k + 1)).cutoff : ℝ) := by
  let P := (sparseChainOf f hf).stage k
  have h := (chosenSparseStep f hf P).f_large
  rw [← sparseChainOf_next_cutoff f hf k] at h
  have hn : 3 ≤ ((sparseChainOf f hf).stage (k + 1)).cutoff := by
    rw [sparseChainOf_next_cutoff]
    exact (chosenSparseStep f hf P).n_ge_three
  exact sparseCeil_strict_threshold P.delta_pos P.delta_lt_one hn h

end CriticalTrees.Optimality
