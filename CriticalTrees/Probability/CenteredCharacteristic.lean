module

public import CriticalTrees.Probability.CharacteristicTaylor
public import CriticalTrees.Probability.CharacteristicGap
public import CriticalTrees.Probability.CharacteristicPowers
public import CriticalTrees.Probability.IntegerMoments

/-! # Actual centered integer characteristic functions and quantitative comparison -/

@[expose] public section

open MeasureTheory Complex

namespace CriticalTrees.Probability

noncomputable def integerMean (p : PMF ℤ) : ℝ := ∫ z : ℤ, (z : ℝ) ∂p.toMeasure

noncomputable def integerVariance (p : PMF ℤ) : ℝ :=
  ∫ z : ℤ, ((z : ℝ) - integerMean p) ^ 2 ∂p.toMeasure

noncomputable def integerCentralThird (p : PMF ℤ) : ℝ :=
  ∫ z : ℤ, |(z : ℝ) - integerMean p| ^ 3 ∂p.toMeasure

noncomputable def centeredIntegerCharFun (p : PMF ℤ) (t : ℝ) : ℂ :=
  ∫ z : ℤ, Complex.exp ((t : ℂ) * (((z : ℝ) - integerMean p : ℝ) : ℂ) * I) ∂p.toMeasure

theorem centeredIntegerCharFun_factor (p : PMF ℤ) (t : ℝ) :
    centeredIntegerCharFun p t =
      Complex.exp (-(t : ℂ) * (integerMean p : ℂ) * I) * integerCharFun p t := by
  rw [centeredIntegerCharFun, integerCharFun, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have harg : (t : ℂ) * (((z : ℝ) - integerMean p : ℝ) : ℂ) * I =
      -(t : ℂ) * (integerMean p : ℂ) * I + (t : ℂ) * z * I := by
    push_cast
    ring
  rw [harg, Complex.exp_add]

@[simp] theorem norm_centeredIntegerCharFun (p : PMF ℤ) (t : ℝ) :
    ‖centeredIntegerCharFun p t‖ = ‖integerCharFun p t‖ := by
  rw [centeredIntegerCharFun_factor, norm_mul]
  have harg : -(t : ℂ) * (integerMean p : ℂ) * I = ((-t * integerMean p : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem norm_centeredIntegerCharFun_le_exp (p : PMF ℤ) {γ : ℝ}
    (hγ : 0 ≤ γ) (ha : γ ≤ (p (-1)).toReal) (hb : γ ≤ (p 0).toReal)
    {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖centeredIntegerCharFun p t‖ ≤ Real.exp (-(γ / Real.pi ^ 2 * t ^ 2)) := by
  rw [norm_centeredIntegerCharFun]
  exact norm_integerCharFun_le_exp p hγ ha hb ht

theorem integerVariance_nonneg (p : PMF ℤ) : 0 ≤ integerVariance p :=
  integral_nonneg fun _ => sq_nonneg _

theorem integerCentralThird_nonneg (p : PMF ℤ) : 0 ≤ integerCentralThird p :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem integral_centered_intCast_eq_zero (p : PMF ℤ)
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure) :
    (∫ z : ℤ, ((z : ℝ) - integerMean p) ∂p.toMeasure) = 0 := by
  rw [integral_sub (integrable_intCast_of_abs_cube h3) (integrable_const (integerMean p))]
  simp only [integral_const, probReal_univ, one_smul, integerMean, sub_self]

theorem centeredIntegerCharFun_quadratic_remainder (p : PMF ℤ)
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure) (t : ℝ) :
    ‖centeredIntegerCharFun p t - (1 - ((integerVariance p * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      |t| ^ 3 * integerCentralThird p := by
  have hc3 := integrable_centered_abs_cube (m := integerMean p) h3
  have h := norm_integral_exp_imag_sub_quadratic_le_thirdMoment p.toMeasure
    (fun z : ℤ => (z : ℝ) - integerMean p) (measurable_of_countable _).aemeasurable hc3 t
  rw [integral_centered_intCast_eq_zero p h3] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at h
  change ‖centeredIntegerCharFun p t -
    (1 - (t : ℂ) ^ 2 * (integerVariance p : ℂ) / 2)‖ ≤ |t| ^ 3 * integerCentralThird p at h
  have hpoly : (t : ℂ) ^ 2 * (integerVariance p : ℂ) / 2 =
      ((integerVariance p * t ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rwa [hpoly] at h

/-- Quantitative Gaussian comparison from only an actual third absolute moment. -/
theorem norm_centeredIntegerCharFun_sub_gaussian_le (p : PMF ℤ)
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure) (t : ℝ) :
    ‖centeredIntegerCharFun p t - (Real.exp (-(integerVariance p * t ^ 2 / 2)) : ℂ)‖ ≤
      |t| ^ 3 * integerCentralThird p + (integerVariance p * t ^ 2 / 2) ^ 2 := by
  let v := integerVariance p * t ^ 2 / 2
  have hv : 0 ≤ v := div_nonneg (mul_nonneg (integerVariance_nonneg p) (sq_nonneg t)) (by norm_num)
  have hgauss : ‖(1 - (v : ℂ)) - (Real.exp (-v) : ℂ)‖ ≤ v ^ 2 := by
    have heq : (1 - (v : ℂ)) - (Real.exp (-v) : ℂ) =
        (((1 - v) - Real.exp (-v) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact abs_exp_neg_sub_linear_le_sq hv
  calc
    _ ≤ ‖centeredIntegerCharFun p t - (1 - (v : ℂ))‖ +
        ‖(1 - (v : ℂ)) - (Real.exp (-v) : ℂ)‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (centeredIntegerCharFun p t) (1 - (v : ℂ)) (Real.exp (-v) : ℂ)
    _ ≤ |t| ^ 3 * integerCentralThird p + v ^ 2 :=
      add_le_add (centeredIntegerCharFun_quadratic_remainder p h3 t) hgauss

/-- A common contraction turns the one-step cubic comparison into an actual
`n+1`-fold characteristic power estimate on the full Fourier interval. -/
theorem norm_centeredIntegerCharFun_pow_sub_gaussian_pow_le (p : PMF ℤ)
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure)
    {γ d : ℝ} (hγ : 0 ≤ γ) (ha : γ ≤ (p (-1)).toReal) (hb : γ ≤ (p 0).toReal)
    (_hd : 0 ≤ d) (hdγ : d ≤ γ / Real.pi ^ 2) (hdv : d ≤ integerVariance p / 2)
    {t : ℝ} (ht : |t| ≤ Real.pi) (n : ℕ) :
    ‖centeredIntegerCharFun p t ^ (n + 1) -
        (Real.exp (-(integerVariance p * t ^ 2 / 2)) : ℂ) ^ (n + 1)‖ ≤
      (n + 1 : ℝ) * (Real.exp (-(d * t ^ 2))) ^ n *
        (|t| ^ 3 * integerCentralThird p + (integerVariance p * t ^ 2 / 2) ^ 2) := by
  have hz : ‖centeredIntegerCharFun p t‖ ≤ Real.exp (-(d * t ^ 2)) :=
    (norm_centeredIntegerCharFun_le_exp p hγ ha hb ht).trans
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdγ (sq_nonneg t))))
  have hw : ‖(Real.exp (-(integerVariance p * t ^ 2 / 2)) : ℂ)‖ ≤ Real.exp (-(d * t ^ 2)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hdv (sq_nonneg t)
    nlinarith
  have hpower := norm_pow_succ_sub_pow_succ_le (centeredIntegerCharFun p t)
    (Real.exp (-(integerVariance p * t ^ 2 / 2)) : ℂ) (Real.exp_pos _).le hz hw n
  apply hpower.trans
  apply mul_le_mul_of_nonneg_left (norm_centeredIntegerCharFun_sub_gaussian_le p h3 t)
  exact mul_nonneg (by positivity) (pow_nonneg (Real.exp_pos _).le n)

end CriticalTrees.Probability
