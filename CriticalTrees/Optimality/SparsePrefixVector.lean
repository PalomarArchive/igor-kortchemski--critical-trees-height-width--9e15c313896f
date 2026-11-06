module

public import CriticalTrees.Optimality.SparsePrefix
public import Mathlib.Algebra.BigOperators.Fin

/-! # The finite vector associated with a sparse prefix -/

@[expose] public section

open scoped BigOperators NNReal

namespace CriticalTrees.Optimality.SparsePrefix

noncomputable def vector (P : SparsePrefix) : Fin (P.cutoff + 1) → ℝ≥0 :=
  fun i => P.weights i.val

theorem support_subset_range (P : SparsePrefix) :
    P.weights.support ⊆ Finset.range (P.cutoff + 1) := by
  intro k hk
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (P.support_le k (Finsupp.mem_support_iff.mp hk)))

theorem vector_mass (P : SparsePrefix) :
    (∑ i, (P.vector i : ℝ)) = sparseMass P.weights := by
  unfold sparseMass
  rw [Finsupp.sum_of_support_subset P.weights P.support_subset_range (fun _ a => (a : ℝ))
    (by intros; simp), Finset.sum_range]
  rfl

theorem vector_moment (P : SparsePrefix) :
    (∑ i, (i.val : ℝ) * (P.vector i : ℝ)) = sparseMoment P.weights := by
  unfold sparseMoment
  rw [Finsupp.sum_of_support_subset P.weights P.support_subset_range
    (fun k a => (k : ℝ) * (a : ℝ)) (by intros; simp), Finset.sum_range]
  rfl

theorem vector_zero_pos (P : SparsePrefix) : 0 < P.vector 0 := by
  change 0 < P.weights 0
  rw [P.leaf]
  norm_num

theorem vector_one_pos (P : SparsePrefix) : ∃ j, j.val = 1 ∧ 0 < P.vector j := by
  refine ⟨⟨1, by have := P.cutoff_ge_two; omega⟩, rfl, ?_⟩
  change 0 < P.weights 1
  rw [P.unary]
  norm_num

theorem vector_higher_pos (P : SparsePrefix) : ∃ j, 2 ≤ j.val ∧ 0 < P.vector j := by
  refine ⟨⟨2, by have := P.cutoff_ge_two; omega⟩, le_rfl, ?_⟩
  change 0 < P.weights 2
  rw [P.binary]
  norm_num

theorem vector_mass_eq (P : SparsePrefix) :
    (∑ i, (P.vector i : ℝ)) = 1 - P.epsilon := by
  rw [P.vector_mass]
  dsimp [epsilon]
  ring

theorem vector_mean_eq (P : SparsePrefix) :
    (∑ i, (i.val : ℝ) * (P.vector i : ℝ)) + P.epsilon = 1 - P.delta := by
  rw [P.vector_moment]
  dsimp [epsilon, delta]
  ring

end CriticalTrees.Optimality.SparsePrefix
