module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Genuine probability laws obtained from finite nonnegative weights -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace CriticalTrees.Probability

noncomputable def finiteWeightLaw {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) : PMF α :=
  PMF.normalize (fun i => (w i : ℝ≥0∞))
    (by
      rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
      exact_mod_cast hw)
    (by rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]; exact ENNReal.coe_ne_top)

theorem finiteWeightLaw_apply {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (i : α) :
    finiteWeightLaw w hw i = (w i : ℝ≥0∞) / (∑ j, w j : ℝ≥0) := by
  rw [finiteWeightLaw, PMF.normalize_apply, tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
  rfl

theorem finiteWeightLaw_apply_toReal {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (i : α) :
    (finiteWeightLaw w hw i).toReal = (w i : ℝ) / ∑ j, (w j : ℝ) := by
  rw [finiteWeightLaw_apply, ENNReal.toReal_div]
  simp only [ENNReal.coe_toReal, NNReal.coe_sum]

theorem integral_finiteWeightLaw {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (f : α → ℝ) :
    (∫ i, f i ∂(finiteWeightLaw w hw).toMeasure) =
      (∑ i, (w i : ℝ) * f i) / ∑ i, (w i : ℝ) := by
  rw [PMF.integral_eq_sum]
  simp_rw [finiteWeightLaw_apply_toReal, smul_eq_mul, div_mul_eq_mul_div]
  rw [Finset.sum_div]

end CriticalTrees.Probability
