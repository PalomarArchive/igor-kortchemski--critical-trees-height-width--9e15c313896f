module

public import CriticalTrees.Probability.IntegerFourier
public import CriticalTrees.Probability.GaussianFourier

/-! # Rescaled lattice inversion and the Gaussian comparison integral -/

@[expose] public section

open MeasureTheory Complex Set
open scoped BigOperators

namespace CriticalTrees.Probability

theorem continuous_integerCharFun (p : PMF ℤ) : Continuous (integerCharFun p) := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · exact fun _ => (measurable_of_countable _).aestronglyMeasurable
  · exact fun _ => Filter.Eventually.of_forall fun _ => by simp [Complex.norm_exp]
  · exact integrable_const 1
  · exact Filter.Eventually.of_forall fun _ => by fun_prop

noncomputable def scaledIntegerKernel (p : PMF ℤ) (n : ℕ) (m a t : ℝ) : ℂ :=
  (Ioc (-(Real.pi * a)) (Real.pi * a)).indicator
    (fun t => integerCharFun p (t / a) ^ n *
      Complex.exp (-(((t / a : ℝ) : ℂ) * n * m * I))) t

theorem integrable_scaledIntegerKernel (p : PMF ℤ) (n : ℕ) (m a : ℝ) :
    Integrable (scaledIntegerKernel p n m a) := by
  unfold scaledIntegerKernel
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hc : Continuous (fun t : ℝ => integerCharFun p (t / a) ^ n *
      Complex.exp (-(((t / a : ℝ) : ℂ) * n * m * I))) := by
    have := continuous_integerCharFun p
    fun_prop
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem scaled_iid_sum_fourier (p : PMF ℤ) (n : ℕ) (k : ℤ) (m : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ((a * ((Measure.pi (fun _ : Fin n => p.toMeasure))
      {ω | (∑ i, ω i) = k}).toReal : ℝ) : ℂ) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, scaledIntegerKernel p n m a t *
        Complex.exp (-((t : ℂ) * (((k : ℝ) - n * m) / a : ℝ) * I)) := by
  rw [Complex.ofReal_mul, iid_sum_fourier]
  let F : ℝ → ℂ := fun t => integerCharFun p t ^ n *
    Complex.exp (-((t : ℂ) * k * I))
  have hscale : (∫ t in (-Real.pi)..Real.pi, F t) =
      a⁻¹ • ∫ t in (-(Real.pi * a))..(Real.pi * a), F (t / a) := by
    rw [intervalIntegral.integral_comp_div _ ha.ne', smul_smul,
      inv_mul_cancel₀ ha.ne', one_smul]
    congr 1 <;> field_simp
  have hkernel : (∫ t in (-(Real.pi * a))..(Real.pi * a), F (t / a)) =
      ∫ t : ℝ, scaledIntegerKernel p n m a t *
        Complex.exp (-((t : ℂ) * (((k : ℝ) - n * m) / a : ℝ) * I)) := by
    rw [intervalIntegral.integral_of_le (by nlinarith [mul_pos Real.pi_pos ha]), ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    unfold scaledIntegerKernel
    by_cases ht : t ∈ Ioc (-(Real.pi * a)) (Real.pi * a)
    · rw [indicator_of_mem ht, indicator_of_mem ht]
      dsimp [F]
      rw [mul_assoc (integerCharFun p (t / a) ^ n), ← Complex.exp_add]
      congr 2
      push_cast
      field_simp
      ring
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
  change (a : ℂ) * ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, F t) = _
  rw [hscale, hkernel, Complex.real_smul]
  generalize (∫ t : ℝ, scaledIntegerKernel p n m a t *
    Complex.exp (-((t : ℂ) * (((k : ℝ) - n * m) / a : ℝ) * I))) = J
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp

theorem abs_scaled_iid_sum_sub_gaussian_le (p : PMF ℤ) (n : ℕ) (k : ℤ) (m : ℝ)
    {a : ℝ} (ha : 0 < a) :
    |a * ((Measure.pi (fun _ : Fin n => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal -
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(((k : ℝ) - n * m) / a) ^ 2 / 2)| ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ‖scaledIntegerKernel p n m a t - (Real.exp (-t ^ 2 / 2) : ℂ)‖ := by
  let x : ℝ := ((k : ℝ) - n * m) / a
  let E : ℝ → ℂ := fun t => Complex.exp (-((t : ℂ) * x * I))
  have hE : ∀ t, ‖E t‖ = 1 := by intro t; simp [E, Complex.norm_exp]
  have hG : Integrable (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ)) := by
    have h := (integrable_exp_neg_mul_sq (show (0:ℝ) < 1 / 2 by norm_num)).ofReal (𝕜 := ℂ)
    convert h using 1
    funext t
    congr 2
    ring
  have hi1 : Integrable (fun t => scaledIntegerKernel p n m a t * E t) :=
    (integrable_scaledIntegerKernel p n m a).mul_bdd (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun t => (hE t).le)
  have hi2 : Integrable (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ) * E t) :=
    hG.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun t => (hE t).le)
  have heq :
      (((a * ((Measure.pi (fun _ : Fin n => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal -
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        (scaledIntegerKernel p n m a t - (Real.exp (-t ^ 2 / 2) : ℂ)) * E t := by
    rw [Complex.ofReal_sub, scaled_iid_sum_fourier p n k m ha,
      standardGaussian_density_fourier, ← mul_sub, ← integral_sub hi1 hi2]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    ring
  have hnorm := norm_integral_le_integral_norm (μ := volume)
    (fun t : ℝ => (scaledIntegerKernel p n m a t - (Real.exp (-t ^ 2 / 2) : ℂ)) * E t)
  simp only [norm_mul, hE, mul_one] at hnorm
  have hnormEq := congrArg norm heq
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul] at hnormEq
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = (1 / (2 * Real.pi) : ℝ) := by
    simp [Real.norm_of_nonneg Real.pi_pos.le]
  rw [hc] at hnormEq
  rw [hnormEq]
  exact mul_le_mul_of_nonneg_left hnorm (by positivity)

end CriticalTrees.Probability
