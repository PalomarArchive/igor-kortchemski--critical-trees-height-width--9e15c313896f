module

public import CriticalTrees.Cauchy.InverseDefinitions
public import CriticalTrees.Cauchy.ResidualRegularity
public import CriticalTrees.Probability.PositiveIntegralScale
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The actual residual integral on its positive unit-interval domain -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Cauchy

theorem continuousOn_inverse_residual (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ContinuousOn (fun x : ℝ => 1 / (x * ell μ x)) (Set.Ioc 0 1) := by
  apply continuousOn_const.div
    (continuousOn_id.mul ((continuousOn_ell μ hm).mono Set.Ioc_subset_Icc_self))
  intro x hx
  exact mul_ne_zero hx.1.ne' (ell_pos μ hm hne hx.1 hx.2).ne'

theorem inverse_residual_pos (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 0 < 1 / (x * ell μ x) :=
  one_div_pos.mpr (mul_pos hx.1 (ell_pos μ hm hne hx.1 hx.2))

theorem intervalIntegrable_inverse_residual (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {a b : ℝ} (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    IntervalIntegrable (fun x : ℝ => 1 / (x * ell μ x)) volume a b :=
  Probability.intervalIntegrable_of_continuousOn_Ioc (continuousOn_inverse_residual μ hm hne) ha hb

@[simp] theorem survivalScale_one (μ : PMF ℕ) : survivalScale μ 1 = 0 := by
  simp [survivalScale]

theorem strictAntiOn_survivalScale (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    StrictAntiOn (survivalScale μ) (Set.Ioc 0 1) :=
  Probability.strictAntiOn_integral_to_one (continuousOn_inverse_residual μ hm hne)
    (fun _ hx => inverse_residual_pos μ hm hne hx)

theorem continuousOn_survivalScale (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ContinuousOn (survivalScale μ) (Set.Ioc 0 1) :=
  Probability.continuousOn_integral_to_one (continuousOn_inverse_residual μ hm hne)

theorem survivalScale_nonneg (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 1) : 0 ≤ survivalScale μ s := by
  have h := (strictAntiOn_survivalScale μ hm hne).antitoneOn hs
    (show (1 : ℝ) ∈ Set.Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) hs.2
  simpa only [survivalScale_one] using h

theorem survivalScale_log_lower (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 1) : -Real.log s / (μ 0).toReal ≤ survivalScale μ s := by
  have hb : 0 < (μ 0).toReal := by simpa only [ell_one] using ell_pos μ hm hne zero_lt_one le_rfl
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x * (μ 0).toReal)) (Set.Icc s 1) :=
    continuousOn_const.div (continuousOn_id.mul continuousOn_const)
      (fun x hx => mul_ne_zero (hs.1.trans_le hx.1).ne' hb.ne')
  have hmono := intervalIntegral.integral_mono_on hs.2
    (hcont.intervalIntegrable_of_Icc hs.2)
    (intervalIntegrable_inverse_residual μ hm hne hs ⟨zero_lt_one, le_rfl⟩)
    (fun x hx => one_div_le_one_div_of_le
      (mul_pos (hs.1.trans_le hx.1) (ell_pos μ hm hne (hs.1.trans_le hx.1) hx.2))
      (mul_le_mul_of_nonneg_left (ell_le_zero_atom μ hm (hs.1.trans_le hx.1).le hx.2)
        (hs.1.trans_le hx.1).le))
  have heq : (∫ x in s..1, 1 / (x * (μ 0).toReal)) = -Real.log s / (μ 0).toReal := by
    have hfun : (fun x : ℝ => 1 / (x * (μ 0).toReal)) =
        (fun x : ℝ => (1 / (μ 0).toReal) * (1 / x)) := by funext x; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_one_div_of_pos hs.1 zero_lt_one]
    simp only [one_div, Real.log_inv]
    ring
  rwa [heq] at hmono

end CriticalTrees.Cauchy
