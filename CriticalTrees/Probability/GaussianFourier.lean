module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The correctly normalized Gaussian Fourier integral -/

@[expose] public section

open MeasureTheory Complex

namespace CriticalTrees.Probability

theorem integral_standardGaussian_fourier (x : ℝ) :
    (∫ t : ℝ, (Real.exp (-t ^ 2 / 2) : ℂ) *
      Complex.exp (-((t : ℂ) * x * Complex.I))) =
      ((Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (-(x : ℂ))
  have hp : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
      push_cast; ring]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [hp] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with t
    rw [Complex.ofReal_exp]
    push_cast
    rw [mul_comm]
    congr 2 <;> ring
  · rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring

theorem standardGaussian_density_fourier (x : ℝ) :
    (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, (Real.exp (-t ^ 2 / 2) : ℂ) *
        Complex.exp (-((t : ℂ) * x * Complex.I)) := by
  rw [integral_standardGaussian_fourier]
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hid : (Real.sqrt (2 * Real.pi))⁻¹ =
      (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    field_simp
    nlinarith
  rw [hid]
  push_cast
  ring

theorem integrable_abs_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Integrable (fun t : ℝ => |t| ^ j * Real.exp (-b * t ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb
    (show (-1 : ℝ) < (j : ℝ) by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have hn : Integrable (fun t : ℝ => ‖t ^ (j : ℝ) * Real.exp (-b * t ^ 2)‖) := h.norm
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.rpow_natCast, abs_pow] using hn

end CriticalTrees.Probability
