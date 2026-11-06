module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! # Reciprocal substitution on positive finite intervals -/

@[expose] public section

namespace CriticalTrees.Probability

/-- Substitution `x=1/y`, valid for an outer function continuous only on
`(0,1]`. The endpoint `s=1` is included. -/
theorem integral_eq_reciprocal_substitution {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioc 0 1)) {s : ℝ} (hs : 0 < s) (hsone : s ≤ 1) :
    (∫ x in s..1, f x) = ∫ y in (1 : ℝ)..(1 / s), f (1 / y) / y ^ 2 := by
  have hbound : 1 ≤ 1 / s := one_le_one_div hs hsone
  have hypos {y : ℝ} (hy : y ∈ Set.uIcc (1 : ℝ) (1 / s)) : 0 < y := by
    rw [Set.uIcc_of_le hbound] at hy
    exact zero_lt_one.trans_le hy.1
  have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) (1 / s),
      HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := by
    intro y hy
    exact hasDerivAt_inv (hypos hy).ne'
  have hdcont : ContinuousOn (fun y : ℝ => -(y ^ 2)⁻¹)
      (Set.uIcc (1 : ℝ) (1 / s)) :=
    ((continuousOn_id.pow 2).inv₀ fun y hy => pow_ne_zero 2 (hypos hy).ne').neg
  have houter : ContinuousOn f ((fun y : ℝ => y⁻¹) '' Set.uIcc (1 : ℝ) (1 / s)) := by
    apply hf.mono
    rintro x ⟨y, hy, rfl⟩
    have hyle : 1 ≤ y := by
      rw [Set.uIcc_of_le hbound] at hy
      exact hy.1
    exact ⟨inv_pos.mpr (hypos hy), by
      simpa only [one_div, inv_one] using
        one_div_le_one_div_of_le (show (0 : ℝ) < 1 from zero_lt_one) hyle⟩
  have hchange := intervalIntegral.integral_comp_mul_deriv' hderiv hdcont houter
  have hleft :
      (∫ y in (1 : ℝ)..(1 / s), (f ∘ fun y : ℝ => y⁻¹) y * (-(y ^ 2)⁻¹)) =
        -(∫ y in (1 : ℝ)..(1 / s), f (1 / y) / y ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [Function.comp_apply, div_eq_mul_inv, one_mul]
    ring
  rw [hleft] at hchange
  change -(∫ y in (1 : ℝ)..(1 / s), f (1 / y) / y ^ 2) =
    ∫ x in (1 : ℝ)⁻¹..(1 / s)⁻¹, f x at hchange
  rw [inv_one, show (1 / s)⁻¹ = s by simp only [one_div, inv_inv],
    intervalIntegral.integral_symm s 1] at hchange
  exact (neg_injective hchange).symm

end CriticalTrees.Probability
