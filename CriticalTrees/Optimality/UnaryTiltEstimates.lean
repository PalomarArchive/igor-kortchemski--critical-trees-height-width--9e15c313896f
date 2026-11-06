module

public import CriticalTrees.Optimality.UnaryTilt
public import CriticalTrees.Optimality.UnaryTiltParameters
public import CriticalTrees.Probability.FiniteExponentialBounds

/-! # Actual integer variance and a lower bound on the prescribed-mean tilt -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

theorem unaryTiltLaw_variance {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) :
    (∫ z : ℤ, ((z : ℝ) - ∫ y : ℤ, (y : ℝ) ∂(unaryTiltLaw ν h0 c θ).toMeasure) ^ 2
      ∂(unaryTiltLaw ν h0 c θ).toMeasure) =
      finiteExpVariance (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ := by
  rw [unaryTiltLaw_mean, integral_unaryTiltLaw, integral_centered_sq_finiteExponentialLaw]

theorem hasDerivAt_unaryTiltLaw_mean {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) :
    HasDerivAt (fun t => ∫ z : ℤ, (z : ℝ) ∂(unaryTiltLaw ν h0 c t).toMeasure)
      (∫ z : ℤ, ((z : ℝ) - ∫ y : ℤ, (y : ℝ) ∂(unaryTiltLaw ν h0 c θ).toMeasure) ^ 2
        ∂(unaryTiltLaw ν h0 c θ).toMeasure) θ := by
  have heq : (fun t => ∫ z : ℤ, (z : ℝ) ∂(unaryTiltLaw ν h0 c t).toMeasure) =
      finiteExpMean (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) :=
    funext (unaryTiltLaw_mean ν h0 c)
  rw [heq, unaryTiltLaw_variance]
  exact hasDerivAt_finiteExpMean _ (unaryWeights_sum_ne_zero ν h0 c) _ θ

theorem unaryTilt_ge_target_gap {K : ℕ} (hK : 1 ≤ K)
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0) (c : ℝ≥0) (ε δ s θ : ℝ)
    (hδ : 0 ≤ δ) (hc : (c : ℝ) ≤ ε) (hθ : 0 ≤ θ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε)
    (hmean : (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ)
    (htarget : (∫ z : ℤ, (z : ℝ) ∂(unaryTiltLaw ν h0 c θ).toMeasure) = -δ + s) :
    s / ((K : ℝ) + 1) ^ 2 ≤ θ := by
  apply finiteExp_tilt_ge_gap_div_sq (unaryWeights ν c) (unaryWeights_sum_ne_zero ν h0 c)
    (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) ((K : ℝ) + 1) (by positivity)
    unaryStep_abs_le θ (-δ + s) s hθ
  · have hz := unaryExpMean_zero_le hK ν h0 c ε δ hδ hc hmass hmean
    linarith
  · rwa [unaryTiltLaw_mean] at htarget

end CriticalTrees.Optimality
