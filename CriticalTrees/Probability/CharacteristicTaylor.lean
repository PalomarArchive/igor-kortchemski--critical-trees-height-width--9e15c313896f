module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Global cubic characteristic-function remainder from a third absolute moment

The pointwise bound uses the unit modulus of the imaginary exponential.
Its absolute constant is 1; no exponential moment is required.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Topology

namespace CriticalTrees.Probability

private theorem hasDerivAt_exp_imag (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * I))
      (Complex.exp ((x : ℂ) * I) * I) x := by
  simpa only [id_eq, Complex.ofReal_one, one_mul] using
    (((hasDerivAt_id x).ofReal_comp).mul_const I).cexp

private theorem hasDerivAt_exp_imag_linear_remainder (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * I) - 1 - (y : ℂ) * I)
      ((Complex.exp ((x : ℂ) * I) - 1) * I) x := by
  have h := ((hasDerivAt_exp_imag x).sub_const 1).sub
    (((hasDerivAt_id x).ofReal_comp).mul_const I)
  refine h.congr_deriv ?_
  simp only [Complex.ofReal_one]
  ring

/-- A global quadratic remainder along the imaginary axis. -/
theorem norm_exp_imag_sub_linear_le_sq (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * I) - 1 - (u : ℂ) * I‖ ≤ |u| ^ 2 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Complex.exp ((x : ℂ) * I) - 1 - (x : ℂ) * I)
    (f' := fun x => (Complex.exp ((x : ℂ) * I) - 1) * I)
    (C := |u|) (s := Set.uIcc 0 u) (x := 0) (y := u)
    (fun x _ => (hasDerivAt_exp_imag_linear_remainder x).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_mul, Complex.norm_I, mul_one]
      calc
        ‖Complex.exp ((x : ℂ) * I) - 1‖ ≤ |x| := by
          simpa only [mul_comm (x : ℂ) I, Real.norm_eq_abs] using
            (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))
        _ ≤ |u| := by simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hx)
    (convex_uIcc 0 u) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero,
    Real.norm_eq_abs, pow_two] using h

private theorem hasDerivAt_exp_imag_quadratic_remainder (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * I) - 1 - (y : ℂ) * I + (y : ℂ) ^ 2 / 2)
      ((Complex.exp ((x : ℂ) * I) - 1 - (x : ℂ) * I) * I) x := by
  have h := (hasDerivAt_exp_imag_linear_remainder x).add
    ((((hasDerivAt_id x).ofReal_comp).pow 2).div_const 2)
  refine h.congr_deriv ?_
  simp only [id_eq, Complex.ofReal_one, Nat.reduceSub,
    one_mul, pow_one, sub_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, sub_neg_eq_add]
  ring

/-- Global cubic remainder, with constant 1, valid for every real argument.
In particular no factor `exp |u|` appears. -/
theorem norm_exp_imag_sub_quadratic_le_cube (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * I) - (1 + (u : ℂ) * I - (u : ℂ) ^ 2 / 2)‖ ≤ |u| ^ 3 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Complex.exp ((x : ℂ) * I) - 1 - (x : ℂ) * I + (x : ℂ) ^ 2 / 2)
    (f' := fun x => (Complex.exp ((x : ℂ) * I) - 1 - (x : ℂ) * I) * I)
    (C := |u| ^ 2) (s := Set.uIcc 0 u) (x := 0) (y := u)
    (fun x _ => (hasDerivAt_exp_imag_quadratic_remainder x).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_mul, Complex.norm_I, mul_one]
      apply (norm_exp_imag_sub_linear_le_sq x).trans
      apply pow_le_pow_left₀ (abs_nonneg x)
      simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hx)
    (convex_uIcc 0 u) Set.left_mem_uIcc Set.right_mem_uIcc
  have heq : Complex.exp ((u : ℂ) * I) - (1 + (u : ℂ) * I - (u : ℂ) ^ 2 / 2) =
      Complex.exp ((u : ℂ) * I) - 1 - (u : ℂ) * I + (u : ℂ) ^ 2 / 2 := by ring
  rw [heq]
  have hz : (0 : ℂ) ^ 2 = 0 := by norm_num
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero,
    hz, zero_div, add_zero, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

/-- Integrating the global imaginary-axis remainder uses only the third
absolute moment. The universal absolute constant is 1. -/
theorem norm_integral_exp_imag_sub_quadratic_le_thirdMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEMeasurable X μ)
    (h3 : Integrable (fun ω => |X ω| ^ 3) μ) (t : ℝ) :
    ‖(∫ ω, Complex.exp ((t : ℂ) * (X ω : ℂ) * I) ∂μ) -
      (1 + (t : ℂ) * ((∫ ω, X ω ∂μ : ℝ) : ℂ) * I -
        (t : ℂ) ^ 2 * ((∫ ω, (X ω) ^ 2 ∂μ : ℝ) : ℂ) / 2)‖ ≤
      |t| ^ 3 * ∫ ω, |X ω| ^ 3 ∂μ := by
  have hs := hX.aestronglyMeasurable
  have hn3 : Integrable (fun ω => ‖X ω‖ ^ 3) μ := by
    simpa only [Real.norm_eq_abs] using h3
  have h1 : Integrable X μ := (integrable_norm_iff hs).mp (by
    simpa only [pow_one] using integrable_norm_pow_of_le hs (show 1 ≤ 3 by decide) hn3)
  have h2 : Integrable (fun ω => (X ω) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_norm_pow_of_le hs (show 2 ≤ 3 by decide) hn3
  have h1c : Integrable (fun ω => (X ω : ℂ)) μ := h1.ofReal
  have h2c : Integrable (fun ω => (X ω : ℂ) ^ 2) μ := by
    apply (h2.ofReal (𝕜 := ℂ)).congr
    exact Filter.Eventually.of_forall fun ω => Complex.ofReal_pow (X ω) 2
  have hlin : Integrable (fun ω => (t : ℂ) * (X ω : ℂ) * I) μ :=
    (h1c.const_mul (t : ℂ)).mul_const I
  have hquad : Integrable (fun ω => (t : ℂ) ^ 2 * (X ω : ℂ) ^ 2 / 2) μ :=
    (h2c.const_mul ((t : ℂ) ^ 2)).div_const 2
  have hsum : Integrable (fun ω => 1 + (t : ℂ) * (X ω : ℂ) * I) μ := by
    convert ((integrable_const (1 : ℂ)).add hlin) using 1
  let P : Ω → ℂ := fun ω => 1 + (t : ℂ) * (X ω : ℂ) * I -
    (t : ℂ) ^ 2 * (X ω : ℂ) ^ 2 / 2
  have hPint : Integrable P μ := ((integrable_const (1 : ℂ)).add hlin).sub hquad
  have hExp : Integrable (fun ω => Complex.exp ((t : ℂ) * (X ω : ℂ) * I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hP : (∫ ω, P ω ∂μ) =
      1 + (t : ℂ) * ((∫ ω, X ω ∂μ : ℝ) : ℂ) * I -
        (t : ℂ) ^ 2 * ((∫ ω, (X ω) ^ 2 ∂μ : ℝ) : ℂ) / 2 := by
    change (∫ ω, 1 + (t : ℂ) * (X ω : ℂ) * I -
      (t : ℂ) ^ 2 * (X ω : ℂ) ^ 2 / 2 ∂μ) = _
    rw [integral_sub hsum hquad,
      integral_add (integrable_const (1 : ℂ)) hlin]
    simp only [integral_const, probReal_univ, one_smul, integral_mul_const,
      integral_const_mul, integral_div]
    simp_rw [← Complex.ofReal_pow, integral_complex_ofReal]
  have hpoint : ∀ ω,
      ‖Complex.exp ((t : ℂ) * (X ω : ℂ) * I) - P ω‖ ≤ |t| ^ 3 * |X ω| ^ 3 := by
    intro ω
    simpa only [P, Complex.ofReal_mul, mul_pow, abs_mul] using
      norm_exp_imag_sub_quadratic_le_cube (t * X ω)
  have hbound := norm_integral_le_of_norm_le (h3.const_mul (|t| ^ 3))
    (Filter.Eventually.of_forall hpoint)
  rw [integral_sub hExp hPint, hP, integral_const_mul] at hbound
  exact hbound

/-- Characteristic-function form for an arbitrary measurable real random
variable with finite third absolute moment, without an exponential moment. -/
theorem norm_charFun_sub_quadratic_le_thirdMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEMeasurable X μ)
    (h3 : Integrable (fun ω => |X ω| ^ 3) μ) (t : ℝ) :
    ‖charFun (μ.map X) t -
      (1 + (t : ℂ) * ((∫ ω, X ω ∂μ : ℝ) : ℂ) * I -
        (t : ℂ) ^ 2 * ((∫ ω, (X ω) ^ 2 ∂μ : ℝ) : ℂ) / 2)‖ ≤
      |t| ^ 3 * ∫ ω, |X ω| ^ 3 ∂μ := by
  rw [charFun_apply_real, integral_map hX (by fun_prop)]
  exact norm_integral_exp_imag_sub_quadratic_le_thirdMoment μ X hX h3 t

end CriticalTrees.Probability
