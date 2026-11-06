module

public import CriticalTrees.Optimality.SparseGapAtoms
public import CriticalTrees.Optimality.SparsePrefixVector
public import CriticalTrees.Optimality.UnaryPerturbation
public import CriticalTrees.Probability.FiniteRestrictionWeights

/-! # Identifying the actual restricted sparse offspring law -/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace CriticalTrees.Optimality.SparseChain

theorem restriction_weights (C : SparseChain) (k x : ℕ) :
    {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1}.indicator C.offspringLaw x =
      ∑ i : Fin ((C.stage k).cutoff + 1), if x = i.val then
        (unaryWeights (C.stage k).vector C.residual.toNNReal i : ℝ≥0∞) else 0 := by
  classical
  let P := C.stage k
  have hg := C.growth k
  by_cases hx : x ≤ P.cutoff
  · have hxnext : x < (C.stage (k + 1)).cutoff := lt_of_le_of_lt hx hg
    have hmem : x ∈ {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1} := by
      change x ≤ (C.stage (k + 1)).cutoff - 1
      omega
    rw [Set.indicator_of_mem hmem, C.offspringLaw_apply_lt_next k x hxnext]
    let j : Fin (P.cutoff + 1) := ⟨x, by omega⟩
    rw [Finset.sum_eq_single j]
    · by_cases h1 : x = 1
      · simp [unaryWeights, SparsePrefix.vector, j, h1, C.residual_toNNReal_coe]
      · simp [unaryWeights, SparsePrefix.vector, j, h1]
    · intro i _ hij
      have hxi : x ≠ i.val := by
        intro he
        apply hij
        apply Fin.ext
        exact he.symm
      simp [hxi]
    · simp
  · have hright : (∑ i : Fin ((C.stage k).cutoff + 1), if x = i.val then
        (unaryWeights (C.stage k).vector C.residual.toNNReal i : ℝ≥0∞) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : x ≠ i.val := by
        intro he
        apply hx
        have hi := i.isLt
        dsimp [P]
        omega
      simp [hne]
    rw [hright]
    by_cases hmem : x ∈ {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1}
    · rw [Set.indicator_of_mem hmem]
      have hxnext : x < (C.stage (k + 1)).cutoff := by
        change x ≤ (C.stage (k + 1)).cutoff - 1 at hmem
        have := (C.stage (k + 1)).cutoff_ge_two
        omega
      rw [C.offspringLaw_apply_lt_next k x hxnext]
      have hw : (C.stage k).weights x = 0 := by
        by_contra hne
        exact hx ((C.stage k).support_le x hne)
      have hx1 : x ≠ 1 := by
        have := P.cutoff_ge_two
        omega
      simp [hw, hx1]
    · exact Set.indicator_of_notMem hmem _

theorem restricted_shifted_law (C : SparseChain) (k : ℕ)
    (hμ : ∃ j ∈ {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1}, j ∈ C.offspringLaw.support) :
    (C.offspringLaw.filter {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1} hμ).map
      (fun j : ℕ => (j : ℤ) - 1) =
      unaryPerturbationLaw (C.stage k).vector (C.stage k).vector_zero_pos
        C.residual.toNNReal := by
  have hbase := Probability.filter_eq_map_finiteWeightLaw C.offspringLaw
    {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1} hμ
    (unaryWeights (C.stage k).vector C.residual.toNNReal)
    (unaryWeights_sum_ne_zero _ (C.stage k).vector_zero_pos _)
    (fun i => i.val) (by
      intro b
      rw [C.restriction_weights k b]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hbi : b = i.val <;> simp [hbi])
  rw [hbase]
  simp only [PMF.map_comp, unaryPerturbationLaw, Function.comp_def]

end CriticalTrees.Optimality.SparseChain
