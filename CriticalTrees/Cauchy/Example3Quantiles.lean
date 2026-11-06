module

public import CriticalTrees.Cauchy.Example3Law

/-! # Quantile product and height scales for the third Cauchy example

The product equivalent is the source's line 969. The height comparison uses the
corrected integral profile; the source's claim with just the exponential factor
and its printed polynomial expansion are left unformalized.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The printed product at source line 969 remains correct for the original
coefficient, although both individual printed scale equivalents are false. -/
theorem example3_centering_mul_scaleIntegral (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    ∀ a, IsStepQuantile μ a →
      Tendsto (fun n : ℕ => centering μ a n * scaleIntegral μ (centering μ a n) /
        (((n : ℝ) / β) * (Real.log (n : ℝ)) ^ (1 - β))) atTop (𝓝 1) := by
  have hh := centering_mul_scaleIntegral_of_profile_product μ hμ
    (R := example3Residual β) (D := example3Scale β) (C := 1 / β) (p := 1 - β)
    (one_div_pos.mpr hβ) ?_ ?_ (example3_tailFirstMoment μ hμ hβ hβ1 hcoeff)
    (example3_scaleIntegral μ hμ hβ hβ1 hcoeff) ?_
  · simpa only [div_eq_mul_inv, one_mul] using hh
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact example3Residual_pos hβ hβ1 hx
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact example3Scale_pos hβ hβ1 hx
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact example3Residual_mul_scale hβ hβ1 hx

/-- The little-o conclusion at source line 969 holds for every step quantile. -/
theorem example3_centering_mul_scaleIntegral_isLittleO (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    ∀ a, IsStepQuantile μ a →
      Asymptotics.IsLittleO atTop
        (fun n : ℕ => centering μ a n * scaleIntegral μ (centering μ a n))
        (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  intro a ha
  apply logPower_equivalent_isLittleO_nat_mul_log (C := 1 / β) (p := 1 - β)
    (one_div_pos.mpr hβ) (by linarith)
  simpa only [div_eq_mul_inv, one_mul] using
    example3_centering_mul_scaleIntegral μ hμ hβ hβ1 hcoeff a ha

/-- Every offspring-quantile height has the corrected profile evaluated at the
centering from any step quantile. Both quantifiers are explicit. -/
theorem example3_heightScale (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    ∀ b, IsStepQuantile μ b → ∀ a, IsOffspringQuantile μ a →
      Tendsto (fun n : ℕ => heightScale μ a n / example3Scale β (centering μ b n))
        atTop (𝓝 1) :=
  heightScale_div_of_scaleIntegral_equivalent μ hμ (example3_scaleIntegral μ hμ hβ hβ1 hcoeff)

end CriticalTrees.Cauchy
