module

public import CriticalTrees.Cauchy.Example3Analysis

/-! # The corrected comparison scale and the printed comparison functions -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

theorem example3Scale_pos {β x : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hx : 1 < x) :
    0 < example3Scale β x :=
  mul_pos (mul_pos (div_pos hβ (sub_pos.mpr hβ1))
    (Real.rpow_pos_of_pos (Real.log_pos hx) _)) (Real.exp_pos _)

theorem example3Scale_tendsto_atTop {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (example3Scale β) atTop atTop := by
  have hu := (tendsto_rpow_atTop hβ).comp Real.tendsto_log_atTop
  have hh := (hu.atTop_mul_atTop₀ (Real.tendsto_exp_atTop.comp hu)).const_mul_atTop
    (div_pos hβ (sub_pos.mpr hβ1))
  unfold example3Scale
  simpa only [Function.comp_def, mul_assoc] using hh

/-- The cancellation underlying the source's surviving product formula. -/
theorem example3Residual_mul_scale {β x : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hx : 1 < x) :
    example3Residual β x * example3Scale β x = (1 / β) * (Real.log x) ^ (1 - β) := by
  have hu := Real.log_pos hx
  have hp : (Real.log x) ^ (1 - 2 * β) * (Real.log x) ^ β = (Real.log x) ^ (1 - β) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  unfold example3Residual example3Scale
  rw [Real.exp_neg]
  field_simp [hβ.ne', (sub_pos.mpr hβ1).ne']
  simpa only [mul_comm β 2] using hp

/-- The corrected residual is smaller than the printed one by a factor tending
 to zero. This assertion is about the explicit profiles only. -/
theorem example3Residual_div_printed_tendsto_zero {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun x : ℝ => example3Residual β x /
      ((1 / β) * (Real.log x) ^ (1 - β) * Real.exp (-(Real.log x) ^ β))) atTop (𝓝 0) := by
  have hh := ((tendsto_rpow_neg_atTop hβ).comp Real.tendsto_log_atTop).const_mul ((1 - β) / β)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hu := Real.log_pos hx
  have hp : (Real.log x) ^ (-β) * (Real.log x) ^ (1 - β) = (Real.log x) ^ (1 - 2 * β) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  simp only [Function.comp_def, example3Residual]
  field_simp [hβ.ne', (Real.rpow_pos_of_pos hu (1 - β)).ne', (Real.exp_pos (-(Real.log x) ^ β)).ne']
  simpa only [mul_comm β 2] using hp

theorem example3Scale_div_printed_tendsto_atTop {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun x : ℝ => example3Scale β x / Real.exp ((Real.log x) ^ β)) atTop atTop := by
  have hh := ((tendsto_rpow_atTop hβ).comp Real.tendsto_log_atTop).const_mul_atTop
    (div_pos hβ (sub_pos.mpr hβ1))
  apply hh.congr'
  filter_upwards [] with x
  simp only [example3Scale, Function.comp_def]
  field_simp

theorem hasDerivAt_rpow_mul_exp_rpow {β p u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => v ^ p * Real.exp (v ^ β))
      ((p * u ^ (p - 1) + β * u ^ (p + β - 1)) * Real.exp (u ^ β)) u := by
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).mul
    ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.ne')).exp)
  convert hd using 1
  rw [show p + β - 1 = p + (β - 1) by ring, Real.rpow_add hu]
  ring

theorem hasDerivAt_example3Scale {β x : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hx : 1 < x) :
    HasDerivAt (example3Scale β)
      ((1 / (x * example3Residual β x)) * (1 + (Real.log x) ^ (-β))) x := by
  have hu := Real.log_pos hx
  have hd := ((hasDerivAt_rpow_mul_exp_rpow (β := β) (p := β) hu).const_mul
    (β / (1 - β))).comp x (Real.hasDerivAt_log (zero_lt_one.trans hx).ne')
  convert hd using 1
  · funext t
    simp only [example3Scale, Function.comp_def]
    ring
  · have hp : (Real.log x) ^ (β - 1) =
        (Real.log x) ^ (-(1 - 2 * β)) * (Real.log x) ^ (-β) := by
      rw [← Real.rpow_add hu]
      congr 1
      ring
    rw [hp, show β + β - 1 = -(1 - 2 * β) by ring,
      ]
    simp only [Real.rpow_neg hu.le]
    unfold example3Residual
    rw [Real.exp_neg]
    field_simp [hβ.ne', (sub_pos.mpr hβ1).ne']
    ring

theorem example3Scale_derivative_factor_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => 1 + (Real.log x) ^ (-β)) atTop (𝓝 1) := by
  simpa only [add_zero, Function.comp_def] using
    ((tendsto_rpow_neg_atTop hβ).comp Real.tendsto_log_atTop).const_add 1

end CriticalTrees.Cauchy
