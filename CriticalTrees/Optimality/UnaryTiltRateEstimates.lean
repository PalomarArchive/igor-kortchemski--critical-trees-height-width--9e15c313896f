module

public import CriticalTrees.Optimality.UnaryTiltEstimates
public import CriticalTrees.Probability.FiniteExponentialRate

/-! # Normalizer and midpoint-rate bounds for the actual tilted family -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

theorem unaryTilt_normalizer_le_one {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) (hθ : 0 ≤ θ)
    (hmean : (∫ z : ℤ, (z : ℝ) ∂(unaryTiltLaw ν h0 c θ).toMeasure) ≤ 0) :
    finiteExpPartition (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ /
        (∑ j, (unaryWeights ν c j : ℝ)) ≤ 1 := by
  have hS : (0 : ℝ) < ∑ j, (unaryWeights ν c j : ℝ) := by
    have h := pos_iff_ne_zero.mpr (unaryWeights_sum_ne_zero ν h0 c)
    exact_mod_cast h
  rw [unaryTiltLaw_mean] at hmean
  have h := finiteExpPartition_le_at_zero_of_mean_nonpos (unaryWeights ν c)
    (unaryWeights_sum_ne_zero ν h0 c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ hθ hmean
  apply (div_le_one hS).mpr
  simpa only [finiteExpPartition, zero_mul, Real.exp_zero, mul_one] using h

theorem unaryTilt_midpoint_rate_ratio_le {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θs θu θr δ s r a : ℝ)
    (hθs : 0 ≤ θs) (hθu : a ≤ θu) (hsr : s ≤ r)
    (hu : (∫ z : ℤ, (z : ℝ) ∂(unaryTiltLaw ν h0 c θu).toMeasure) = -δ + (r + s) / 2)
    (hr : (∫ z : ℤ, (z : ℝ) ∂(unaryTiltLaw ν h0 c θr).toMeasure) = -δ + r) :
    finiteExpRate (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θr (-δ + r) /
        finiteExpRate (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θs (-δ + s) ≤
      Real.exp (-a * (r - s) / 2) := by
  rw [unaryTiltLaw_mean] at hu hr
  have h := finiteExpRate_three_targets_le (unaryWeights ν c)
    (unaryWeights_sum_ne_zero ν h0 c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ))
    θs θu θr (-δ + s) (-δ + (r + s) / 2) (-δ + r) hu hr hθs (by linarith)
  have hpos : 0 < finiteExpRate (unaryWeights ν c)
      (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θs (-δ + s) :=
    mul_pos (finiteExpPartition_pos _ (unaryWeights_sum_ne_zero ν h0 c) _ _) (Real.exp_pos _)
  apply (div_le_iff₀ hpos).mpr
  apply h.trans
  rw [mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpos.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hθu) (sub_nonneg.mpr hsr)]

end CriticalTrees.Optimality
