module

public import CriticalTrees.Cauchy.ExamplesPrimitiveScale
public import CriticalTrees.Cauchy.ExamplesQuantileLogPower

/-! # Generic scale and quantile consequences of residual comparison profiles -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

theorem scaleIntegral_div_of_residual_primitive_ratio (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {R D q : ℝ → ℝ} (hRpos : ∀ᶠ x : ℝ in atTop, 0 < R x)
    (hD : Tendsto D atTop atTop) (hq : Tendsto q atTop (𝓝 1))
    (hd : ∀ᶠ x : ℝ in atTop, HasDerivAt D ((1 / (x * R x)) * q x) x)
    (hell : Tendsto (fun x : ℝ => ellStar μ x / R x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaleIntegral μ x / D x) atTop (𝓝 1) := by
  apply scaleIntegral_div_of_eventual_primitive μ hμ hD hd
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hRpos, hq.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx hRx hqx
    exact mul_pos (one_div_pos.mpr (mul_pos hx hRx)) hqx
  · have hi : Tendsto (fun x : ℝ => R x / ellStar μ x) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using hell.inv₀ one_ne_zero
    have hh := hi.div hq one_ne_zero
    simp only [one_div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), hRpos] with x hx hRx
    have hellx := ellStar_pos μ hμ.1 hμ.nonunary hx.le
    simp only [Pi.div_apply]
    field_simp

/-- A residual profile and an integral profile whose product is a log power
compute the quantile product without solving the centering equation explicitly. -/
theorem centering_mul_scaleIntegral_of_profile_product (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {R D : ℝ → ℝ} {C p : ℝ} (hC : 0 < C)
    (hRpos : ∀ᶠ x : ℝ in atTop, 0 < R x) (hDpos : ∀ᶠ x : ℝ in atTop, 0 < D x)
    (hT : Tendsto (fun x : ℝ => tailFirstMoment μ x / R x) atTop (𝓝 1))
    (hV : Tendsto (fun x : ℝ => scaleIntegral μ x / D x) atTop (𝓝 1))
    (hprod : ∀ᶠ x : ℝ in atTop, R x * D x = C * (Real.log x) ^ p) :
    ∀ a, IsStepQuantile μ a →
      Tendsto (fun n : ℕ => centering μ a n * scaleIntegral μ (centering μ a n) /
        ((n : ℝ) * C * (Real.log (n : ℝ)) ^ p)) atTop (𝓝 1) := by
  intro a ha
  have ha' : IsOffspringQuantile μ (fun n => a n + 1) := by
    simpa only [IsOffspringQuantile, IsStepQuantile, stepTail_eq_offspringTail] using ha
  have hb := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hlog := (scale_orders μ hμ ha ha').2.1
  have hp := rpow_ratio_tendsto_one
    ((Real.tendsto_log_atTop.comp hb).eventually_gt_atTop 0)
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0) hlog p
  have hh := (((centering_div_nat_tailFirstMoment_self μ hμ ha).mul (hT.comp hb)).mul
    (hV.comp hb)).mul hp
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [hb.eventually hRpos, hb.eventually hDpos, hb.eventually hprod,
    hb.eventually_gt_atTop 1, eventually_ge_atTop (2 : ℕ)] with n hRn hDn hpn hbn hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans hn1
  have hln := Real.rpow_pos_of_pos (Real.log_pos hn1) p
  have hlb := Real.rpow_pos_of_pos (Real.log_pos hbn) p
  have hTn := hμ.tailFirstMoment_pos (centering μ a n)
  simp only [Function.comp_def]
  field_simp
  linear_combination -(scaleIntegral μ (centering μ a n)) * hpn

theorem heightScale_div_of_scaleIntegral_equivalent (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {D : ℝ → ℝ}
    (hV : Tendsto (fun x : ℝ => scaleIntegral μ x / D x) atTop (𝓝 1)) :
    ∀ b, IsStepQuantile μ b → ∀ a, IsOffspringQuantile μ a →
      Tendsto (fun n : ℕ => heightScale μ a n / D (centering μ b n)) atTop (𝓝 1) := by
  intro b hb a ha
  have hbTop := centering_tendsto_atTop μ hμ hb (hb.tendsto_atTop hμ)
  have hh := (lem_equiv μ hμ hb ha).2.2.1.mul (hV.comp hbTop)
  simp only [one_mul] at hh
  apply hh.congr'
  have hVTop := scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary
  filter_upwards [(hVTop.comp hbTop).eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def]
  exact div_mul_div_cancel₀ hn.ne'

/-- An equivalent of order `n (log n)^p`, for `p < 1`, is little-o of
`n log n`. This is independent of the offspring-law representation. -/
theorem logPower_equivalent_isLittleO_nat_mul_log {u : ℕ → ℝ} {C p : ℝ}
    (hC : 0 < C) (hp : p < 1)
    (hu : Tendsto (fun n : ℕ => u n / ((n : ℝ) * C * (Real.log (n : ℝ)) ^ p))
      atTop (𝓝 1)) :
    Asymptotics.IsLittleO atTop u (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (p - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hh := hu.mul (hpow.const_mul C)
  simp only [mul_zero] at hh
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
  · apply hh.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hln := Real.log_pos hn1
    rw [Real.rpow_sub hln, Real.rpow_one]
    field_simp
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact fun he => False.elim ((mul_pos (zero_lt_one.trans hn1) (Real.log_pos hn1)).ne' he)

end CriticalTrees.Cauchy
