module

public import CriticalTrees.Probability.GaussianFourier

/-! # A Gaussian tail bound from the first weighted moment -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Probability

/-- On the region `|t| ≥ R`, the Gaussian is bounded by `R⁻¹ |t|` times itself.
Integrating gives a tail estimate using only the first weighted Gaussian moment. -/
theorem integral_gaussian_tail_le_inv_mul_weighted {R b : ℝ}
    (hR : 0 < R) (hb : 0 < b) :
    ∫ t in {t : ℝ | R ≤ |t|}, Real.exp (-b * t ^ 2) ≤
      R⁻¹ * ∫ t : ℝ, |t| * Real.exp (-b * t ^ 2) := by
  let S : Set ℝ := {t : ℝ | R ≤ |t|}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs : Continuous (fun t : ℝ => |t|)).measurable
  have hbase : Integrable (fun t : ℝ => Real.exp (-b * t ^ 2)) := by
    simpa using integrable_abs_pow_mul_gaussian hb 0
  have hweight : Integrable (fun t : ℝ => |t| * Real.exp (-b * t ^ 2)) := by
    simpa using integrable_abs_pow_mul_gaussian hb 1
  have hscaled : Integrable (fun t : ℝ => R⁻¹ * (|t| * Real.exp (-b * t ^ 2))) :=
    hweight.const_mul R⁻¹
  have hbaseI : Integrable (S.indicator fun t : ℝ => Real.exp (-b * t ^ 2)) :=
    hbase.indicator hS
  have hscaledI : Integrable
      (S.indicator fun t : ℝ => R⁻¹ * (|t| * Real.exp (-b * t ^ 2))) :=
    hscaled.indicator hS
  have hpoint : ∀ t ∈ S,
      Real.exp (-b * t ^ 2) ≤ R⁻¹ * (|t| * Real.exp (-b * t ^ 2)) := by
    intro t ht
    have hRi : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
    have he : 0 ≤ Real.exp (-b * t ^ 2) := (Real.exp_pos _).le
    have hfactor : R⁻¹ * R ≤ R⁻¹ * |t| := mul_le_mul_of_nonneg_left ht hRi
    calc
      Real.exp (-b * t ^ 2) = (R⁻¹ * R) * Real.exp (-b * t ^ 2) := by
        rw [inv_mul_cancel₀ (ne_of_gt hR), one_mul]
      _ ≤ (R⁻¹ * |t|) * Real.exp (-b * t ^ 2) := mul_le_mul_of_nonneg_right hfactor he
      _ = R⁻¹ * (|t| * Real.exp (-b * t ^ 2)) := by ring
  have hmono := integral_mono_ae hbaseI hscaledI (ae_of_all _ (by
    intro t
    by_cases ht : t ∈ S
    · simpa [ht] using hpoint t ht
    · simp [ht]))
  have hset :
      ∫ t in S, Real.exp (-b * t ^ 2) ≤
        ∫ t in S, R⁻¹ * (|t| * Real.exp (-b * t ^ 2)) := by
    simpa only [integral_indicator hS] using hmono
  calc
    ∫ t in S, Real.exp (-b * t ^ 2) ≤
        ∫ t in S, R⁻¹ * (|t| * Real.exp (-b * t ^ 2)) := hset
    _ ≤ ∫ t : ℝ, R⁻¹ * (|t| * Real.exp (-b * t ^ 2)) :=
      setIntegral_le_integral hscaled (ae_of_all _ (fun t => mul_nonneg (inv_nonneg.mpr hR.le)
        (mul_nonneg (abs_nonneg t) (Real.exp_nonneg _))))
    _ = R⁻¹ * ∫ t : ℝ, |t| * Real.exp (-b * t ^ 2) := integral_const_mul _ _

end CriticalTrees.Probability
