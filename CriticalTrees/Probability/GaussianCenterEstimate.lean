module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Turning a Gaussian local estimate into a near-center estimate -/

@[expose] public section

namespace CriticalTrees.Probability

theorem abs_standardGaussian_sub_one_le (x : ℝ) :
    |Real.exp (-(x ^ 2 / 2)) - 1| ≤ x ^ 2 / 2 := by
  have hupper : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith [Real.add_one_le_exp (-(x ^ 2 / 2))]

/-- A bounded residual and a uniform lower scale bound control the density error. -/
theorem abs_scaled_mass_sub_center_le {σ σ₀ t R C g P y : ℝ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (ht : 0 < t) (hR : 0 ≤ R) (hg : 0 ≤ g)
    (hy : |y| ≤ R)
    (hlocal : |σ * t * P - g * Real.exp (-((y / (σ * t)) ^ 2 / 2))| ≤ C / t) :
    |σ * t * P - g| ≤ C / t + g * ((R / (σ₀ * t)) ^ 2 / 2) := by
  have hσpos : 0 < σ := hσ₀.trans_le hσ
  have hr : |y / (σ * t)| ≤ R / (σ₀ * t) := by
    rw [abs_div, abs_of_pos (mul_pos hσpos ht)]
    exact div_le_div₀ (by positivity) hy (mul_pos hσ₀ ht) (mul_le_mul_of_nonneg_right hσ ht.le)
  have hsq : (y / (σ * t)) ^ 2 ≤ (R / (σ₀ * t)) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (y / (σ * t))) hr 2
  have hgerr : |g * Real.exp (-((y / (σ * t)) ^ 2 / 2)) - g| ≤
      g * ((R / (σ₀ * t)) ^ 2 / 2) := by
    rw [← mul_sub_one, abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left
      ((abs_standardGaussian_sub_one_le _).trans (div_le_div_of_nonneg_right hsq (by norm_num))) hg
  exact (abs_sub_le (σ * t * P)
    (g * Real.exp (-((y / (σ * t)) ^ 2 / 2))) g).trans (add_le_add hlocal hgerr)

end CriticalTrees.Probability
