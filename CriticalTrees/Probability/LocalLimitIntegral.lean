module

public import CriticalTrees.Probability.IntegerFourierScaled
public import CriticalTrees.Probability.CenteredCharacteristic

/-! # Integrating a quantitative characteristic-function estimate

The input estimate is kept explicit here; this helper is not the local limit
theorem. Its eventual application must supply the actual centered iid estimate.
-/

@[expose] public section

open MeasureTheory Complex Set

namespace CriticalTrees.Probability

theorem scaledIntegerKernel_eq_centered_pow (p : PMF ℤ) (n : ℕ) (a t : ℝ)
    (ht : t ∈ Ioc (-(Real.pi * a)) (Real.pi * a)) :
    scaledIntegerKernel p n (integerMean p) a t = centeredIntegerCharFun p (t / a) ^ n := by
  rw [scaledIntegerKernel, indicator_of_mem ht, centeredIntegerCharFun_factor, mul_pow,
    ← Complex.exp_nat_mul, mul_comm]
  congr 2
  ring

noncomputable def gaussianWeightedMoment (c : ℝ) (j : ℕ) : ℝ :=
  ∫ t : ℝ, |t| ^ j * Real.exp (-c * t ^ 2)

theorem gaussianWeightedMoment_nonneg (c : ℝ) (j : ℕ) :
    0 ≤ gaussianWeightedMoment c j :=
  integral_nonneg fun t => mul_nonneg (pow_nonneg (abs_nonneg t) _) (Real.exp_pos _).le

/-- Integrating the interior error and an elementary weighted Gaussian tail.
The law-dependent interior estimate must be proved by the caller. -/
theorem integral_scaledIntegerKernel_error_le (p : PMF ℤ) (n : ℕ)
    {a ε B D c : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : 0 < c)
    (hinner : ∀ t : ℝ, |t| ≤ Real.pi * a →
      ‖centeredIntegerCharFun p (t / a) ^ n - (Real.exp (-t ^ 2 / 2) : ℂ)‖ ≤
        ε * (B * |t| ^ 3 + D * |t| ^ 4) * Real.exp (-c * t ^ 2)) :
    (∫ t : ℝ, ‖scaledIntegerKernel p n (integerMean p) a t -
      (Real.exp (-t ^ 2 / 2) : ℂ)‖) ≤
      ε * (B * gaussianWeightedMoment c 3 + D * gaussianWeightedMoment c 4) +
        (Real.pi * a)⁻¹ * gaussianWeightedMoment (1 / 2) 1 := by
  let H : ℝ → ℝ := fun t =>
    ε * (B * |t| ^ 3 + D * |t| ^ 4) * Real.exp (-c * t ^ 2)
  let T : ℝ → ℝ := fun t => (Real.pi * a)⁻¹ * (|t| * Real.exp (-(1 / 2) * t ^ 2))
  have hH : Integrable H := by
    have h := (((integrable_abs_pow_mul_gaussian hc 3).const_mul B).add
      ((integrable_abs_pow_mul_gaussian hc 4).const_mul D)).const_mul ε
    convert h using 1
    funext t
    dsimp [H]
    ring
  have hT : Integrable T := by
    simpa only [pow_one] using
      (integrable_abs_pow_mul_gaussian (show (0:ℝ) < 1/2 by norm_num) 1).const_mul
        (Real.pi * a)⁻¹
  have hG : Integrable (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ)) := by
    have h := (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).ofReal (𝕜 := ℂ)
    convert h using 1
    funext t
    congr 2
    ring
  have herror : Integrable (fun t : ℝ => ‖scaledIntegerKernel p n (integerMean p) a t -
      (Real.exp (-t ^ 2 / 2) : ℂ)‖) :=
    ((integrable_scaledIntegerKernel p n (integerMean p) a).sub hG).norm
  have hpoint : ∀ t : ℝ, ‖scaledIntegerKernel p n (integerMean p) a t -
      (Real.exp (-t ^ 2 / 2) : ℂ)‖ ≤ H t + T t := by
    intro t
    have hH0 : 0 ≤ H t := by dsimp [H]; positivity
    have hT0 : 0 ≤ T t := by dsimp [T]; positivity
    by_cases ht : t ∈ Ioc (-(Real.pi * a)) (Real.pi * a)
    · rw [scaledIntegerKernel_eq_centered_pow p n a t ht]
      exact (hinner t (abs_le.mpr ⟨ht.1.le, ht.2⟩)).trans (le_add_of_nonneg_right hT0)
    · have hR : 0 < Real.pi * a := mul_pos Real.pi_pos ha
      have habs : Real.pi * a ≤ |t| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with ht | ht
        · exact le_trans (by linarith) (neg_le_abs t)
        · exact ht.le.trans (le_abs_self t)
      rw [scaledIntegerKernel, indicator_of_notMem ht, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply le_trans _ (le_add_of_nonneg_left hH0)
      have hcoeff : 1 ≤ (Real.pi * a)⁻¹ * |t| := by
        rw [← div_eq_inv_mul, le_div_iff₀ hR, one_mul]
        exact habs
      dsimp [T]
      have he : -t ^ 2 / 2 = -(1 / 2) * t ^ 2 := by ring
      rw [he]
      nlinarith [Real.exp_pos (-(1 / 2) * t ^ 2)]
  have hle := integral_mono_ae herror (hH.add hT) (ae_of_all _ hpoint)
  calc
    _ ≤ ∫ t : ℝ, H t + T t := hle
    _ = _ := by
      rw [integral_add hH hT]
      have hHi : (∫ t : ℝ, H t) =
          ε * (B * gaussianWeightedMoment c 3 + D * gaussianWeightedMoment c 4) := by
        have heq : H = fun t => ε * (B * (|t| ^ 3 * Real.exp (-c * t ^ 2)) +
            D * (|t| ^ 4 * Real.exp (-c * t ^ 2))) := by funext t; dsimp [H]; ring
        rw [heq, integral_const_mul, integral_add
          ((integrable_abs_pow_mul_gaussian hc 3).const_mul B)
          ((integrable_abs_pow_mul_gaussian hc 4).const_mul D), integral_const_mul,
          integral_const_mul]
        rfl
      rw [hHi]
      congr 1
      dsimp [T, gaussianWeightedMoment]
      rw [integral_const_mul]
      simp only [pow_one]

/-- Algebraic assembly of the Fourier comparison with a positive uniform
lower bound on the standard deviation. The interior estimate is still an
explicit input to be discharged in the final local limit theorem. -/
theorem scaled_local_error_le_constant (p : PMF ℤ) {n : ℕ} (hn : 1 ≤ n)
    (k : ℤ) {σ s B D c : ℝ} (hs : 0 < s) (hσ : s ≤ σ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 < c)
    (hinner : ∀ t : ℝ, |t| ≤ Real.pi * (σ * Real.sqrt n) →
      ‖centeredIntegerCharFun p (t / (σ * Real.sqrt n)) ^ n -
        (Real.exp (-t ^ 2 / 2) : ℂ)‖ ≤
        (1 / Real.sqrt n) * (B * |t| ^ 3 + D * |t| ^ 4) * Real.exp (-c * t ^ 2)) :
    |σ * Real.sqrt n * ((Measure.pi (fun _ : Fin n => p.toMeasure))
      {ω | (∑ i, ω i) = k}).toReal -
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(((k : ℝ) - n * integerMean p) / (σ * Real.sqrt n)) ^ 2 / 2)| ≤
      ((1 / (2 * Real.pi)) *
        (B * gaussianWeightedMoment c 3 + D * gaussianWeightedMoment c 4 +
          (Real.pi * s)⁻¹ * gaussianWeightedMoment (1 / 2) 1)) / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hσ0 : 0 < σ := hs.trans_le hσ
  have ha : 0 < σ * Real.sqrt n := mul_pos hσ0 hroot
  have hL := integral_scaledIntegerKernel_error_le p n ha (by positivity) hB hD hc hinner
  have houter := abs_scaled_iid_sum_sub_gaussian_le p n k (integerMean p) ha
  have hrec : (Real.pi * (σ * Real.sqrt n))⁻¹ ≤ (Real.pi * s)⁻¹ / Real.sqrt n := by
    have hden : Real.pi * (s * Real.sqrt n) ≤ Real.pi * (σ * Real.sqrt n) := by gcongr
    have hi := one_div_le_one_div_of_le (show 0 < Real.pi * (s * Real.sqrt n) by positivity) hden
    simpa only [one_div, mul_inv_rev, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, one_mul] using hi
  calc
    _ ≤ (1 / (2 * Real.pi)) *
        ((1 / Real.sqrt n) * (B * gaussianWeightedMoment c 3 + D * gaussianWeightedMoment c 4) +
          (Real.pi * (σ * Real.sqrt n))⁻¹ * gaussianWeightedMoment (1 / 2) 1) :=
      houter.trans (mul_le_mul_of_nonneg_left hL (by positivity))
    _ ≤ (1 / (2 * Real.pi)) *
        ((1 / Real.sqrt n) * (B * gaussianWeightedMoment c 3 + D * gaussianWeightedMoment c 4) +
          ((Real.pi * s)⁻¹ / Real.sqrt n) * gaussianWeightedMoment (1 / 2) 1) := by
      gcongr
      exact gaussianWeightedMoment_nonneg _ _
    _ = _ := by ring

end CriticalTrees.Probability
