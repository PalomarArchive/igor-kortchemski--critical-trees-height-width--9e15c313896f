module

public import CriticalTrees.Cauchy.InverseContinuity
public import CriticalTrees.Cauchy.ScaleDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Endpoint-safe substitution through the actual survival integral -/

@[expose] public section

namespace CriticalTrees.Cauchy

theorem continuousOn_ell_inverse (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ContinuousOn (fun x => ell μ (inverseSurvivalScale μ x)) (Set.Ici 0) :=
  (continuousOn_ell μ hm).comp (continuousOn_inverseSurvivalScale μ hm hne)
    (fun x _ => ⟨(inverseSurvivalScale_mem μ x).1.le, (inverseSurvivalScale_mem μ x).2⟩)

theorem integral_ell_inverse_to_scale (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..survivalScale μ s, ell μ (inverseSurvivalScale μ x)) = -Real.log s := by
  let H : ℝ → ℝ := fun x => ell μ (inverseSurvivalScale μ x)
  have hsub : Set.uIcc s 1 ⊆ Set.Ioc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hs.2]
    exact fun x hx => ⟨hs.1.trans_le hx.1, hx.2⟩
  have hcont := (continuousOn_survivalScale μ hm hne).mono hsub
  have hderiv : ∀ x ∈ Set.Ioo (min s 1) (max s 1),
      HasDerivWithinAt (survivalScale μ) (-(1 / (x * ell μ x))) (Set.Ioi x) x := by
    rw [min_eq_left hs.2, max_eq_right hs.2]
    intro x hx
    exact (hasDerivAt_survivalScale μ hm hne ⟨hs.1.trans hx.1, hx.2⟩).hasDerivWithinAt
  have hdc := ((continuousOn_inverse_residual μ hm hne).mono hsub).neg
  have hH : ContinuousOn H (survivalScale μ '' Set.uIcc s 1) := by
    apply (continuousOn_ell_inverse μ hm hne).mono
    rintro y ⟨x, hx, rfl⟩
    exact survivalScale_nonneg μ hm hne (hsub hx)
  have hchange := intervalIntegral.integral_comp_mul_deriv'' hcont hderiv hdc hH
  have hleft : (∫ x in s..1, (H ∘ survivalScale μ) x * (-(1 / (x * ell μ x)))) =
      Real.log s := by
    calc
      _ = ∫ x in s..1, -(1 / x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' := hsub hx
        change ell μ (inverseSurvivalScale μ (survivalScale μ x)) * (-(1 / (x * ell μ x))) = _
        rw [inverse_survivalScale μ hm hne hx']
        field_simp [(ell_pos μ hm hne hx'.1 hx'.2).ne']
      _ = _ := by
        rw [intervalIntegral.integral_neg, integral_one_div_of_pos hs.1 zero_lt_one]
        simp only [one_div, Real.log_inv, neg_neg]
  rw [hleft, survivalScale_one, intervalIntegral.integral_symm] at hchange
  change (∫ x in (0 : ℝ)..survivalScale μ s, H x) = -Real.log s
  linarith

theorem integral_ell_inverse (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ x in (0 : ℝ)..y, ell μ (inverseSurvivalScale μ x)) =
      -Real.log (inverseSurvivalScale μ y) := by
  simpa only [survivalScale_inverse μ hm hne hy] using
    integral_ell_inverse_to_scale μ hm hne (inverseSurvivalScale_mem μ y)

end CriticalTrees.Cauchy
