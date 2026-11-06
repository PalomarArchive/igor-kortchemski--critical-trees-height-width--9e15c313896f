module

public import CriticalTrees.Probability.IntegerMoments

/-! # Uniform bounds on centered moments from raw third moments -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Probability

theorem abs_le_one_add_cube (x : ℝ) : |x| ≤ 1 + |x| ^ 3 := by
  rcases le_total |x| 1 with hx | hx
  · linarith [pow_nonneg (abs_nonneg x) 3]
  · nlinarith [sq_nonneg (|x| - 1),
      mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg |x|)]

theorem abs_integer_integral_le_one_add_third (p : PMF ℤ)
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure) :
    |∫ z : ℤ, (z : ℝ) ∂p.toMeasure| ≤
      1 + ∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure := by
  have h1 := (integrable_intCast_of_abs_cube h3).norm
  calc
    _ ≤ ∫ z : ℤ, |(z : ℝ)| ∂p.toMeasure := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun z : ℤ => (z : ℝ)) (μ := p.toMeasure))
    _ ≤ ∫ z : ℤ, 1 + |(z : ℝ)| ^ 3 ∂p.toMeasure := by
      apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using h1)
        ((integrable_const (1 : ℝ)).add h3)
      exact ae_of_all _ fun z => abs_le_one_add_cube (z : ℝ)
    _ = _ := by rw [integral_add (integrable_const _) h3]; simp

theorem centered_third_moment_le_uniform (p : PMF ℤ) {β : ℝ}
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure)
    (hβ : (∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure) ≤ β) :
    (∫ z : ℤ, |(z : ℝ) - (∫ x : ℤ, (x : ℝ) ∂p.toMeasure)| ^ 3 ∂p.toMeasure) ≤
      4 * (β + (1 + β) ^ 3) := by
  apply (integral_centered_abs_cube_le h3).trans
  have hm : |∫ z : ℤ, (z : ℝ) ∂p.toMeasure| ≤ 1 + β :=
    (abs_integer_integral_le_one_add_third p h3).trans (add_le_add le_rfl hβ)
  gcongr

end CriticalTrees.Probability
