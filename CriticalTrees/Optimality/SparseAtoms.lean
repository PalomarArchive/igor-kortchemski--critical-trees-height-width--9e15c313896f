module

public import CriticalTrees.Optimality.SparseChainLaw

/-! # Finite prefixes and atoms of the completed sparse law -/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace CriticalTrees.Optimality.SparseChain

theorem support_last (C : SparseChain) (k : ℕ) :
    C.support (k + 2) = (C.stage k).cutoff := by
  cases k with
  | zero => simp [support, C.initial, SparsePrefix.initial]
  | succ k => rfl

theorem weights_eq_sum_single (C : SparseChain) (k : ℕ) :
    (C.stage k).weights = ∑ i ∈ Finset.range (k + 3),
      Finsupp.single (C.support i) (Real.toNNReal (C.mass i)) := by
  induction k with
  | zero =>
    norm_num [C.initial, SparsePrefix.initial, Finset.sum_range_succ, support, mass,
      Real.toNNReal_div]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Finset.sum_range_succ, ← ih]
    conv_lhs => rw [C.step k]
    simp [SparsePrefix.extend, support, mass]

theorem weights_apply_eq_sum (C : SparseChain) (k x : ℕ) :
    ((C.stage k).weights x : ℝ≥0∞) =
      ∑ i ∈ Finset.range (k + 3),
        if x = C.support i then ENNReal.ofReal (C.mass i) else 0 := by
  classical
  rw [C.weights_eq_sum_single]
  simp only [Finsupp.finsetSum_apply, ENNReal.ofNNReal_finsetSum, Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : C.support i = x
  · subst x
    simp [ENNReal.ofReal]
  · simp [h, Ne.symm h]

noncomputable def residual (C : SparseChain) : ℝ≥0∞ :=
  1 - ∑' i, ENNReal.ofReal (C.mass i)

theorem offspringLaw_apply (C : SparseChain) (x : ℕ) :
    C.offspringLaw x =
      (∑' i, if x = C.support i then ENNReal.ofReal (C.mass i) else 0) +
        if x = 1 then C.residual else 0 := by
  classical
  rw [offspringLaw, PMF.map_apply]
  simp_rw [Law.unaryCompletion_apply]
  have hsplit (i : ℕ) :
      (if x = C.support i then ENNReal.ofReal (C.mass i) +
        (if i = 1 then C.residual else 0) else 0) =
      (if x = C.support i then ENNReal.ofReal (C.mass i) else 0) +
        (if x = C.support i then (if i = 1 then C.residual else 0) else 0) := by
    split_ifs <;> simp
  simp_rw [show 1 - ∑' i, ENNReal.ofReal (C.mass i) = C.residual from rfl, hsplit]
  rw [ENNReal.tsum_add]
  congr 1
  rw [tsum_eq_single 1]
  · simp [support, residual]
  · intro i hi
    simp [hi]

theorem offspringLaw_apply_le_cutoff (C : SparseChain) (k x : ℕ)
    (hx : x ≤ (C.stage k).cutoff) :
    C.offspringLaw x = ((C.stage k).weights x : ℝ≥0∞) +
      if x = 1 then C.residual else 0 := by
  classical
  rw [C.offspringLaw_apply, C.weights_apply_eq_sum]
  congr 1
  apply tsum_eq_sum
  intro i hi
  have hki : k + 2 < i := by
    have : ¬ i < k + 3 := by simpa only [Finset.mem_range] using hi
    omega
  have hsupport := C.support_strictMono hki
  rw [C.support_last] at hsupport
  have hne : x ≠ C.support i := by omega
  simp [hne]

end CriticalTrees.Optimality.SparseChain
