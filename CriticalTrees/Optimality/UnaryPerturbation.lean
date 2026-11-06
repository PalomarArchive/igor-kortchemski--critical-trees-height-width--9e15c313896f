module

public import CriticalTrees.Probability.FiniteWeights

/-! # The actual finite family obtained by adding unary mass

This defines the family used in source `lem:localLDP`. Its large-deviation
estimate is a separate, as yet unproved obligation.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace CriticalTrees.Optimality

noncomputable def unaryWeights {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (c : ℝ≥0) (i : Fin (K + 1)) : ℝ≥0 :=
  ν i + if i.val = 1 then c else 0

theorem unaryWeights_sum {K : ℕ} (hK : 1 ≤ K) (ν : Fin (K + 1) → ℝ≥0)
    (c : ℝ≥0) : ∑ i, unaryWeights ν c i = (∑ i, ν i) + c := by
  let j : Fin (K + 1) := ⟨1, by omega⟩
  have heq : (fun i : Fin (K + 1) => if i.val = 1 then c else 0) =
      fun i => if i = j then c else 0 := by
    funext i
    simp only [Fin.ext_iff, j]
  simp [unaryWeights, Finset.sum_add_distrib, heq]

theorem unaryWeights_sum_ne_zero {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) : ∑ i, unaryWeights ν c i ≠ 0 := by
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro i _
    exact zero_le
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    simpa [unaryWeights] using h0

noncomputable def unaryPerturbationLaw {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) : PMF ℤ :=
  (Probability.finiteWeightLaw (unaryWeights ν c) (unaryWeights_sum_ne_zero ν h0 c)).map
    (fun i => (i.val : ℤ) - 1)

theorem unaryPerturbationLaw_atom {K : ℕ} (hK : 1 ≤ K)
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0) (c : ℝ≥0) (j : Fin (K + 1)) :
    (unaryPerturbationLaw ν h0 c ((j.val : ℤ) - 1)).toReal =
      ((ν j : ℝ) + if j.val = 1 then (c : ℝ) else 0) /
        ((∑ i, (ν i : ℝ)) + c) := by
  have hinj : Function.Injective (fun i : Fin (K + 1) => (i.val : ℤ) - 1) := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℤ) - 1 = (j.val : ℤ) - 1 at hij
    omega
  have hmap : unaryPerturbationLaw ν h0 c ((j.val : ℤ) - 1) =
      Probability.finiteWeightLaw (unaryWeights ν c) (unaryWeights_sum_ne_zero ν h0 c) j := by
    rw [unaryPerturbationLaw, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [ite_eq_right]
      intro heq
      exact hij (hinj heq.symm)
    · simp
  rw [hmap, Probability.finiteWeightLaw_apply_toReal]
  have hsum : (∑ i, (unaryWeights ν c i : ℝ)) = (∑ i, (ν i : ℝ)) + c := by
    exact_mod_cast unaryWeights_sum hK ν c
  rw [hsum]
  by_cases hj : j.val = 1 <;> simp [unaryWeights, hj]

end CriticalTrees.Optimality
