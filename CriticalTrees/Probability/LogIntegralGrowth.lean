module

public import CriticalTrees.Probability.LogIntegralBounds
public import CriticalTrees.StableTrees.Defs
import Mathlib.Tactic

/-! # Growth of logarithmic integrals with a positive monotone numerator -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem monotone_log_integral_tendsto_atTop {H : ℝ → ℝ}
    (hH : Monotone H) (hpos : ∀ x : ℝ, 0 < H x) :
    Tendsto (fun y : ℝ => ∫ t in (1 : ℝ)..y, H t / t) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.const_mul_atTop (hpos 1))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  simpa only [div_one] using (monotone_log_integral_bounds hH zero_lt_one hy).1

/-- Any fixed multiplicative terminal band supplies a logarithmic lower bound. -/
theorem terminal_band_le_log_integral {H : ℝ → ℝ}
    (hH : Monotone H) (hpos : ∀ x : ℝ, 0 < H x)
    {A y : ℝ} (hA : 1 ≤ A) (hy : A ≤ y) :
    H (y / A) * Real.log A ≤ ∫ t in (1 : ℝ)..y, H t / t := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hypos : 0 < y := hApos.trans_le hy
  have hstart : 1 ≤ y / A := (le_div_iff₀ hApos).mpr (by simpa using hy)
  have hstop : y / A ≤ y := div_le_self hypos.le hA
  have hband := (monotone_log_integral_bounds hH (zero_lt_one.trans_le hstart) hstop).1
  have heq : y / (y / A) = A := by field_simp
  rw [heq] at hband
  apply hband.trans
  apply intervalIntegral.integral_mono_interval hstart hstop le_rfl _
    (intervalIntegrable_monotone_div_id hH zero_lt_one (hA.trans hy))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact div_nonneg (hpos t).le (zero_lt_one.trans ht.1).le

/-- For a slowly varying numerator, the integral grows faster than the
numerator itself. This is an actual integral, with integrability already
supplied by `intervalIntegrable_monotone_div_id`. -/
theorem slowlyVarying_log_integral_div_tendsto_atTop {H : ℝ → ℝ}
    (hH : Monotone H) (hpos : ∀ x : ℝ, 0 < H x) (hslow : StableTrees.SlowlyVarying H) :
    Tendsto (fun y : ℝ => (∫ t in (1 : ℝ)..y, H t / t) / H y) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let A : ℝ := Real.exp (max b 0 + 1)
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hlog : b < Real.log A := by
    dsimp [A]
    rw [Real.log_exp]
    exact lt_of_le_of_lt (le_max_left b 0) (lt_add_one _)
  have hlim : Tendsto (fun y : ℝ => (H (y / A) / H y) * Real.log A)
      atTop (𝓝 (Real.log A)) := by
    have h := (hslow (1 / A) (one_div_pos.mpr hApos)).mul_const (Real.log A)
    simpa only [one_mul, one_div_mul_eq_div] using h
  filter_upwards [hlim.eventually (eventually_gt_nhds hlog), eventually_ge_atTop A] with y hy hyA
  apply hy.le.trans
  have hbnd := div_le_div_of_nonneg_right (terminal_band_le_log_integral hH hpos hA hyA) (hpos y).le
  convert hbnd using 1
  ring

end CriticalTrees.Probability
