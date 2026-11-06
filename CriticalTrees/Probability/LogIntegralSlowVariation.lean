module

public import CriticalTrees.Probability.LogIntegralGrowth
import Mathlib.Tactic

/-! # Slow variation of the logarithmic integral of a positive monotone numerator -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

/-- Ratios for dilations at least one determine all positive dilation ratios. -/
theorem slowlyVarying_of_ratios_ge_one {f : ℝ → ℝ}
    (h : ∀ c : ℝ, 1 ≤ c → Tendsto (fun x : ℝ => f (c * x) / f x) atTop (𝓝 1)) :
    StableTrees.SlowlyVarying f := by
  intro c hc
  by_cases hc1 : 1 ≤ c
  · exact h c hc1
  · have hi1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr (le_of_not_ge hc1)
    have hbase : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
    have hi := ((h c⁻¹ hi1).comp hbase).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [Function.comp_def, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
      inv_div, inv_one] using hi

/-- The integral is slowly varying, although its growth exceeds the numerator. -/
theorem slowlyVarying_monotone_log_integral {H : ℝ → ℝ}
    (hH : Monotone H) (hpos : ∀ x : ℝ, 0 < H x) (hslow : StableTrees.SlowlyVarying H) :
    StableTrees.SlowlyVarying (fun y : ℝ => ∫ t in (1 : ℝ)..y, H t / t) := by
  let Z : ℝ → ℝ := fun y => ∫ t in (1 : ℝ)..y, H t / t
  have hZ : Tendsto Z atTop atTop := monotone_log_integral_tendsto_atTop hH hpos
  have hZpos : ∀ᶠ y : ℝ in atTop, 0 < Z y := hZ.eventually (eventually_gt_atTop 0)
  have hsmall : Tendsto (fun y : ℝ => H y / Z y) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp
      (slowlyVarying_log_integral_div_tendsto_atTop hH hpos hslow)
  apply slowlyVarying_of_ratios_ge_one
  intro c hc
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have hboundlim : Tendsto (fun y : ℝ =>
      ((H (c * y) / H y) * (H y / Z y)) * Real.log c) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hslow c hcpos).mul hsmall).mul_const (Real.log c)
  have hdiff : Tendsto (fun y : ℝ => (Z (c * y) - Z y) / Z y) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hboundlim
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hZpos] with y hy hzy
      have hypos : 0 < y := zero_lt_one.trans_le hy
      have hyc : y ≤ c * y := le_mul_of_one_le_left hypos.le hc
      have hi1 := intervalIntegrable_monotone_div_id hH zero_lt_one hy
      have hi2 := intervalIntegrable_monotone_div_id hH hypos hyc
      have hsub : Z (c * y) - Z y = ∫ t in y..c * y, H t / t := by
        have h := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        dsimp [Z]
        linarith
      rw [hsub]
      apply div_nonneg _ hzy.le
      apply intervalIntegral.integral_nonneg hyc
      intro t ht
      exact div_nonneg (hpos t).le (hypos.trans_le ht.1).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hZpos] with y hy hzy
      have hypos : 0 < y := zero_lt_one.trans_le hy
      have hyc : y ≤ c * y := le_mul_of_one_le_left hypos.le hc
      have hi1 := intervalIntegrable_monotone_div_id hH zero_lt_one hy
      have hi2 := intervalIntegrable_monotone_div_id hH hypos hyc
      have hsub : Z (c * y) - Z y = ∫ t in y..c * y, H t / t := by
        have h := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        dsimp [Z]
        linarith
      have hb := (monotone_log_integral_bounds hH hypos hyc).2
      have hratio : c * y / y = c := mul_div_cancel_right₀ c hypos.ne'
      rw [hratio] at hb
      rw [hsub]
      calc
        (∫ t in y..c * y, H t / t) / Z y ≤ (H (c * y) * Real.log c) / Z y :=
          div_le_div_of_nonneg_right hb hzy.le
        _ = ((H (c * y) / H y) * (H y / Z y)) * Real.log c := by
          rw [div_mul_div_cancel₀ (hpos y).ne']
          ring
  have htarget := (tendsto_const_nhds (x := (1 : ℝ))).add hdiff
  apply (show Tendsto (fun y : ℝ => 1 + (Z (c * y) - Z y) / Z y) atTop (𝓝 1) from
    by simpa only [add_zero] using htarget).congr'
  filter_upwards [hZpos] with y hy
  change 1 + (Z (c * y) - Z y) / Z y = Z (c * y) / Z y
  field_simp
  ring

end CriticalTrees.Probability
