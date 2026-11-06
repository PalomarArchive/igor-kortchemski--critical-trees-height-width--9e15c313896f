module

public import CriticalTrees.Cauchy.TailScaleDefinitions
public import CriticalTrees.Cauchy.TailMeanSlowVariation
public import CriticalTrees.Probability.SlowVariationReciprocal
public import CriticalTrees.Probability.LogIntegralSlowVariation
import Mathlib.Tactic

/-! # The actual tail-expectation scale is slowly varying and diverges

The positive reciprocal tail mean is monotone and slowly varying by proved
properties of the actual offspring law. Generic logarithmic integral bounds
then apply without additional analytic assumptions.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem monotone_inv_tailFirstMoment (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Monotone (fun x : ℝ => (tailFirstMoment μ x)⁻¹) := by
  intro x y hxy
  exact inv_le_inv₀ (hμ.tailFirstMoment_pos x) (hμ.tailFirstMoment_pos y) |>.mpr
    (antitone_tailFirstMoment μ hμ.1 hxy)

theorem tailScaleIntegral_eq_log_integral (μ : PMF ℕ) (y : ℝ) :
    tailScaleIntegral μ y = ∫ x in (1 : ℝ)..y, (tailFirstMoment μ x)⁻¹ / x := by
  unfold tailScaleIntegral
  apply intervalIntegral.integral_congr
  intro x _
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]

theorem intervalIntegrable_tailScaleIntegrand (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {y : ℝ} (hy : 1 ≤ y) :
    IntervalIntegrable (fun x : ℝ => 1 / (x * tailFirstMoment μ x)) volume 1 y := by
  have h := Probability.intervalIntegrable_monotone_div_id
    (monotone_inv_tailFirstMoment μ hμ) zero_lt_one hy
  simpa only [div_eq_mul_inv, mul_inv_rev, one_mul] using h

theorem tailScaleIntegral_slowlyVarying_and_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    StableTrees.SlowlyVarying (tailScaleIntegral μ) ∧
      Tendsto (tailScaleIntegral μ) atTop atTop := by
  have hpos : ∀ x : ℝ, 0 < (tailFirstMoment μ x)⁻¹ := fun x => inv_pos.mpr (hμ.tailFirstMoment_pos x)
  have hslow := Probability.slowlyVarying_inv (tailFirstMoment_slowlyVarying μ hμ)
  have heq : tailScaleIntegral μ =
      (fun y : ℝ => ∫ x in (1 : ℝ)..y, (tailFirstMoment μ x)⁻¹ / x) :=
    funext (tailScaleIntegral_eq_log_integral μ)
  rw [heq]
  exact ⟨Probability.slowlyVarying_monotone_log_integral
      (monotone_inv_tailFirstMoment μ hμ) hpos hslow,
    Probability.monotone_log_integral_tendsto_atTop (monotone_inv_tailFirstMoment μ hμ) hpos⟩

/-- The scale grows faster than the reciprocal actual tail mean. -/
theorem tailFirstMoment_mul_tailScaleIntegral_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Tendsto (fun y : ℝ => tailFirstMoment μ y * tailScaleIntegral μ y) atTop atTop := by
  have hpos : ∀ x : ℝ, 0 < (tailFirstMoment μ x)⁻¹ := fun x => inv_pos.mpr (hμ.tailFirstMoment_pos x)
  have h := Probability.slowlyVarying_log_integral_div_tendsto_atTop
    (monotone_inv_tailFirstMoment μ hμ) hpos
    (Probability.slowlyVarying_inv (tailFirstMoment_slowlyVarying μ hμ))
  apply h.congr'
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [tailScaleIntegral_eq_log_integral]
  simp only [div_inv_eq_mul, mul_comm]

end CriticalTrees.Cauchy
