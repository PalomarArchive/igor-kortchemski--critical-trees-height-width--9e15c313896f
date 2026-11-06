module

public import CriticalTrees.Cauchy.Example3SlowVariation
public import CriticalTrees.Cauchy.Example3Tail
public import CriticalTrees.Cauchy.Example3ScaleAnalysis
public import CriticalTrees.Cauchy.Example3TailBridge
public import CriticalTrees.Cauchy.Example3ScaleBridge

/-! # Corrected residual and integral scales for the third example

The coefficient is the source's original coefficient. The corrected statements
and the refutations of the printed equivalents passed independent review in
`docs/source-reviews/example3-early-review.md` in the coordinator checkout.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem example3_tailFirstMoment (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => tailFirstMoment μ x / example3Residual β x) atTop (𝓝 1) := by
  apply tailFirstMoment_div_of_coefficient_tail_equivalent μ hμ
    (example3Residual_measurable β) ?_ (example3Residual_slowlyVarying hβ hβ1)
    (summable_example3Density hβ hβ1) ?_ (example3_tail_sum_tendsto hβ hβ1) hcoeff
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact example3Residual_pos hβ hβ1 hx
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact div_pos (example3Coefficient_pos hβ hβ1 hn1) (zero_lt_one.trans hn1)

/-- R7: the corrected residual equivalent for the actual law. -/
theorem example3_ellStar (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => ellStar μ x / example3Residual β x) atTop (𝓝 1) :=
  ellStar_div_of_tailFirstMoment_equivalent μ hμ (example3_tailFirstMoment μ hμ hβ hβ1 hcoeff)

/-- R7: the corrected integral-scale equivalent for the actual law. -/
theorem example3_scaleIntegral (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaleIntegral μ x / example3Scale β x) atTop (𝓝 1) := by
  apply scaleIntegral_div_of_residual_primitive_ratio μ hμ
    (R := example3Residual β) (q := fun x => 1 + (Real.log x) ^ (-β)) ?_
    (example3Scale_tendsto_atTop hβ hβ1) (example3Scale_derivative_factor_tendsto hβ) ?_
    (example3_ellStar μ hμ hβ hβ1 hcoeff)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact example3Residual_pos hβ hβ1 hx
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hasDerivAt_example3Scale hβ hβ1 hx

/-- The ratio to the source's printed residual equivalent actually tends to zero. -/
theorem example3_ellStar_div_printed_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => ellStar μ x /
      ((1 / β) * (Real.log x) ^ (1 - β) * Real.exp (-(Real.log x) ^ β))) atTop (𝓝 0) := by
  have hh := (example3_ellStar μ hμ hβ hβ1 hcoeff).mul
    (example3Residual_div_printed_tendsto_zero hβ hβ1)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact div_mul_div_cancel₀ (example3Residual_pos hβ hβ1 hx).ne'

/-- The ratio to the source's printed integral-scale equivalent diverges. -/
theorem example3_scaleIntegral_div_printed_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaleIntegral μ x / Real.exp ((Real.log x) ^ β)) atTop atTop := by
  have hh := (example3_scaleIntegral μ hμ hβ hβ1 hcoeff).pos_mul_atTop zero_lt_one
    (example3Scale_div_printed_tendsto_atTop hβ hβ1)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact div_mul_div_cancel₀ (example3Scale_pos hβ hβ1 hx).ne'

/-- In particular the printed residual equivalent is false. -/
theorem example3_ellStar_not_printed_equivalent (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    ¬ Tendsto (fun x : ℝ => ellStar μ x /
      ((1 / β) * (Real.log x) ^ (1 - β) * Real.exp (-(Real.log x) ^ β))) atTop (𝓝 1) := by
  intro hh
  have he := tendsto_nhds_unique (example3_ellStar_div_printed_tendsto_zero μ hμ hβ hβ1 hcoeff) hh
  exact zero_ne_one he

/-- In particular the printed integral-scale equivalent is false. -/
theorem example3_scaleIntegral_not_printed_equivalent (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    ¬ Tendsto (fun x : ℝ => scaleIntegral μ x / Real.exp ((Real.log x) ^ β)) atTop (𝓝 1) :=
  not_tendsto_nhds_of_tendsto_atTop
    (example3_scaleIntegral_div_printed_tendsto_atTop μ hμ hβ hβ1 hcoeff) 1

/-- Every exponent in the source's open interval is realized by a critical law.
The profile construction chooses its cutoff where the summable first-moment
tail is below one, and realizes the coefficient exactly thereafter. -/
theorem example3_exists : ∀ β : ℝ, 0 < β → β < 1 →
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧ IsLocalCauchy μ ∧
      Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
        atTop (𝓝 1) := by
  intro β hβ hβ1
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < example3Coefficient β x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact example3Coefficient_pos hβ hβ1 hx
  obtain ⟨μ, hμ, heq⟩ := exists_isLocalCauchy_of_summable_profile
    (example3Coefficient β) (example3Coefficient_measurable β) hpos
    (example3Coefficient_slowlyVarying hβ hβ1) (summable_example3Density hβ hβ1)
  refine ⟨μ, hμ.1, hμ, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [heq, tendsto_natCast_atTop_atTop.eventually hpos] with n hn hLn
  rw [hn, div_self hLn.ne']

end CriticalTrees.Cauchy
