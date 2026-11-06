module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Genuine logarithmic integrals of monotone functions

These local bounds supply the fixed-band estimates for the Cauchy integral
scale. No slow-variation or divergence conclusion is assumed.
-/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Probability

theorem intervalIntegrable_monotone_div_id {H : ℝ → ℝ} (hH : Monotone H)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => H t / t) volume a b := by
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc a b) := by
    apply continuousOn_id.inv₀
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  simpa only [div_eq_mul_inv] using hH.intervalIntegrable.mul_continuousOn hinv

/-- Bounds by the endpoint values of the monotone numerator. -/
theorem monotone_log_integral_bounds {H : ℝ → ℝ} (hH : Monotone H)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    H a * Real.log (b / a) ≤ (∫ t in a..b, H t / t) ∧
      (∫ t in a..b, H t / t) ≤ H b * Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  have hI := intervalIntegrable_monotone_div_id hH ha hab
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  have hcalc (c : ℝ) : (∫ t in a..b, c / t) = c * Real.log (b / a) := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]
    rfl
  constructor
  · rw [← hcalc (H a)]
    apply intervalIntegral.integral_mono_on hab
      (by
        change IntervalIntegrable (fun t : ℝ => H a / t) volume a b
        simpa only [div_eq_mul_inv] using hinv.const_mul (H a)) hI
    intro t ht
    exact div_le_div_of_nonneg_right (hH ht.1) (ha.trans_le ht.1).le
  · rw [← hcalc (H b)]
    apply intervalIntegral.integral_mono_on hab hI
      (by
        change IntervalIntegrable (fun t : ℝ => H b / t) volume a b
        simpa only [div_eq_mul_inv] using hinv.const_mul (H b))
    intro t ht
    exact div_le_div_of_nonneg_right (hH ht.2) (ha.trans_le ht.1).le

end CriticalTrees.Probability
