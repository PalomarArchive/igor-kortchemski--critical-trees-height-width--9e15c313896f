module

public import CriticalTrees.Cauchy.Quantile
public import CriticalTrees.Probability.SlowVariationReciprocal
public import CriticalTrees.Probability.ExponentialTruncation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Logarithmic linearization for the scalar Cauchy problem

These are analytic components of `eq:cvCauchy`, with the printed truncated
centering. They do not assert weak convergence or existence of a limit law.
The independent normalization review is item 10 of the Cauchy blueprint audit.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

private theorem witness_mul_self_tendsto_atTop (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L) :
    Tendsto (fun x : ℝ => x * L x) atTop atTop := by
  obtain ⟨C, B₀, hC, _, hp⟩ := Probability.exists_slowlyVarying_potter_reverse
    hmeas hpos hL (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  let B := max B₀ (max 1 N)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one
    ((le_max_left 1 N).trans (le_max_right B₀ (max 1 N)))
  have hLB : 0 < L B := hN B ((le_max_right 1 N).trans (le_max_right _ _))
  let D := Real.sqrt B * L B / C
  have hD : 0 < D := div_pos (mul_pos (Real.sqrt_pos.2 hB) hLB) hC
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_sqrt_atTop.const_mul_atTop hD)
  filter_upwards [hpos, eventually_ge_atTop B] with x hLx hxB
  have hx : 0 < x := hB.trans_le hxB
  have hp' := hp B x (le_max_left _ _) hxB
  rw [← Real.sqrt_eq_rpow] at hp'
  have hbound : L B / (C * Real.sqrt (x / B)) ≤ L x := by
    apply (div_le_iff₀ (mul_pos hC (Real.sqrt_pos.2 (div_pos hx hB)))).2
    nlinarith [(div_le_iff₀ hLx).mp hp']
  calc
    D * Real.sqrt x = x * (L B / (C * Real.sqrt (x / B))) := by
      dsimp only [D]
      rw [Real.sqrt_div hx.le]
      have hsx := Real.sqrt_pos.2 hx
      have hsB := Real.sqrt_pos.2 hB
      field_simp [hC.ne', hsx.ne', hsB.ne']
      nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hB.le]
    _ ≤ x * L x := mul_le_mul_of_nonneg_left hbound hx.le

/-- The bounded negative atom is negligible on the scalar quantile scale. -/
theorem IsStepQuantile.n_div_sq_tendsto_zero {μ : PMF ℕ} {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (hμ : IsLocalCauchy μ) :
    Tendsto (fun n : ℕ => (n : ℝ) / a n ^ 2) atTop (𝓝 0) := by
  obtain ⟨L, hm, hp, hL, hmass⟩ := hμ.2
  have hat := ha.tendsto_atTop hμ
  have hs := ha.mul_witness_div_tendsto_one hμ L hm hp hL hmass
  have hi := tendsto_inv_atTop_zero.comp
    ((witness_mul_self_tendsto_atTop L hm hp hL).comp hat)
  have hh := hs.mul hi
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [hat.eventually hp] with n hn
  simp only [Function.comp_def]
  field_simp [hn.ne']

/-- One-increment Laplace transform at a real argument. -/
noncomputable def stepLaplace (μ : PMF ℕ) (t : ℝ) : ℝ :=
  ∫ k : ℕ, Real.exp (-t * ((k : ℝ) - 1)) ∂μ.toMeasure

theorem integrable_stepLaplace (μ : PMF ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun k : ℕ => Real.exp (-t * ((k : ℝ) - 1))) μ.toMeasure := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp t)
  filter_upwards [] with k
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ht (Nat.cast_nonneg k)]

theorem stepLaplace_pos (μ : PMF ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < stepLaplace μ t := by
  apply integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (integrable_stepLaplace μ ht) |>.2
  simp [Function.support, ne_of_gt (Real.exp_pos _)]

/-- A first-moment bound uniform for small positive arguments. The unbounded
positive tail uses `1 - exp(-u) ≤ u`; only the negative atom needs a local
exponential estimate. -/
theorem stepLaplace_sub_one_bound (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |stepLaplace μ t - 1| ≤
      2 * t * (∫ k : ℕ, |(k : ℝ) - 1| ∂μ.toMeasure) := by
  have hi := (Law.integrable_natCast_of_critical μ hm).sub (integrable_const 1)
  have hpoint (k : ℕ) :
      |Real.exp (-t * ((k : ℝ) - 1)) - 1| ≤ 2 * t * |(k : ℝ) - 1| := by
    cases k with
    | zero => simpa [abs_of_nonneg ht] using (Real.abs_exp_sub_one_le
        (show |t| ≤ 1 by rwa [abs_of_nonneg ht]))
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      simp only [hk, show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]
      have hneg : -t * (k : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (Nat.cast_nonneg k)
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hneg))]
      have he := Real.add_one_le_exp (-t * (k : ℝ))
      nlinarith [mul_nonneg ht (Nat.cast_nonneg k)]
  have he := (integrable_stepLaplace μ ht).sub (integrable_const 1)
  have hEq : stepLaplace μ t - 1 =
      ∫ k : ℕ, (Real.exp (-t * ((k : ℝ) - 1)) - 1) ∂μ.toMeasure := by
    rw [integral_sub (integrable_stepLaplace μ ht) (integrable_const 1)]
    simp [stepLaplace]
  rw [hEq]
  calc
    |∫ k : ℕ, (Real.exp (-t * ((k : ℝ) - 1)) - 1) ∂μ.toMeasure| ≤
        ∫ k : ℕ, |Real.exp (-t * ((k : ℝ) - 1)) - 1| ∂μ.toMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ k : ℕ, 2 * t * |(k : ℝ) - 1| ∂μ.toMeasure :=
      integral_mono he.abs (hi.abs.const_mul (2 * t)) hpoint
    _ = _ := integral_const_mul _ _

private theorem log_linear_bound {x : ℝ} (hx : |x - 1| ≤ 1 / 2) :
    |Real.log x - (x - 1)| ≤ 2 * |x - 1| ^ 2 := by
  have hh : |1 - x| < 1 := by rw [abs_sub_comm]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hh 1
  norm_num only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  have hEq : 1 - x + Real.log (1 - (1 - x)) = Real.log x - (x - 1) := by ring_nf
  rw [hEq, abs_sub_comm 1 x] at h
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - |x - 1|)).2
  nlinarith [sq_nonneg (x - 1)]

/-- The logarithm in the iid Laplace exponent can be replaced by its linear
term, with error tending to zero, for every fixed positive Laplace argument. -/
theorem stepLaplace_log_linear_error (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (Real.log (stepLaplace μ (lam / a n)) - (stepLaplace μ (lam / a n) - 1)))
      atTop (𝓝 0) := by
  let M := ∫ k : ℕ, |(k : ℝ) - 1| ∂μ.toMeasure
  let C := 2 * lam * M
  have hM : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hat := ha.tendsto_atTop hμ
  have ht : Tendsto (fun n => lam / a n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hat
  have hsmall : Tendsto (fun n => C / a n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hat
  have hbound : ∀ᶠ n : ℕ in atTop,
      |stepLaplace μ (lam / a n) - 1| ≤ C / a n := by
    filter_upwards [hat.eventually_gt_atTop 0,
      ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n han htn
    have hh := stepLaplace_sub_one_bound μ hμ.1 (div_nonneg hlam.le han.le) htn.le
    convert hh using 1
    dsimp only [C, M]
    ring
  have hupper : Tendsto (fun n : ℕ => 2 * C ^ 2 * ((n : ℝ) / a n ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (ha.n_div_sq_tendsto_zero hμ).const_mul (2 * C ^ 2)
  apply squeeze_zero_norm' _ hupper
  filter_upwards [hbound, hat.eventually_gt_atTop 0,
    hsmall.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn han hcn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    (n : ℝ) * |Real.log (stepLaplace μ (lam / a n)) -
        (stepLaplace μ (lam / a n) - 1)| ≤
        (n : ℝ) * (2 * |stepLaplace μ (lam / a n) - 1| ^ 2) :=
      mul_le_mul_of_nonneg_left (log_linear_bound (hn.trans hcn.le)) (Nat.cast_nonneg n)
    _ ≤ (n : ℝ) * (2 * (C / a n) ^ 2) := by gcongr
    _ = 2 * C ^ 2 * ((n : ℝ) / a n ^ 2) := by ring

/-- The atom at increment `-1` disappears from the compensated exponent.
Thus only the positive rescaled masses contribute to the limiting integral. -/
theorem scalar_negative_atom_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => (n : ℝ) * (μ 0).toReal *
      (Real.exp (lam / a n) - 1 - lam / a n)) atTop (𝓝 0) := by
  have hat := ha.tendsto_atTop hμ
  have ht : Tendsto (fun n => lam / a n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hat
  have hu : Tendsto (fun n : ℕ => ((μ 0).toReal * lam ^ 2) * ((n : ℝ) / a n ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ha.n_div_sq_tendsto_zero hμ).const_mul ((μ 0).toReal * lam ^ 2)
  apply squeeze_zero_norm' _ hu
  filter_upwards [hat.eventually_gt_atTop 0,
    ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n han htn
  have htn0 : 0 ≤ lam / a n := div_nonneg hlam.le han.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    (n : ℝ) * (μ 0).toReal * |Real.exp (lam / a n) - 1 - lam / a n| ≤
        (n : ℝ) * (μ 0).toReal * (lam / a n) ^ 2 := by
      apply mul_le_mul_of_nonneg_left
        (Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg htn0]; exact htn.le))
      positivity
    _ = (μ 0).toReal * lam ^ 2 * ((n : ℝ) / a n ^ 2) := by ring

/-- Pointwise convergence of the positive-increment histogram on the actual
quantile scale. The `+1` converts an increment bin to its offspring atom.
Domination at zero and infinity is a separate integral-limit obligation. -/
theorem scalar_rescaled_mass_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n : ℝ) * a n * (μ (⌊x * a n⌋₊ + 1)).toReal)
      atTop (𝓝 ((x⁻¹) ^ 2)) := by
  obtain ⟨L, hm, hp, hL, hmass⟩ := hμ.2
  have hat := ha.tendsto_atTop hμ
  let k : ℕ → ℕ := fun n => ⌊x * a n⌋₊ + 1
  let r : ℕ → ℝ := fun n => (k n : ℝ) / a n
  have hr : Tendsto r atTop (𝓝 x) := by
    have hf := (tendsto_nat_floor_mul_div_atTop hx.le).comp hat
    have hi := tendsto_inv_atTop_zero.comp hat
    have hh := hf.add hi
    simpa only [r, k, Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero,
      Function.comp_def] using hh
  have hratio := Probability.slowlyVarying_ratio_of_tendsto_factor hm hp hL hat hr hx
  have hratio' : Tendsto (fun n : ℕ => L (k n : ℝ) / L (a n)) atTop (𝓝 1) := by
    apply hratio.congr'
    filter_upwards [hat.eventually_gt_atTop 0] with n han
    simp only [r, div_mul_cancel₀ _ han.ne']
  have hs := ha.mul_witness_div_tendsto_one hμ L hm hp hL hmass
  have hh := (hs.mul hratio').mul ((hr.inv₀ hx.ne').pow 2)
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [hat.eventually hp, hat.eventually_gt_atTop 0] with n hLn han
  rw [hmass (k n) (by dsimp [k]; omega)]
  dsimp only [r]
  have hk : (k n : ℝ) ≠ 0 := by
    have : 0 < k n := by dsimp [k]; omega
    exact_mod_cast this.ne'
  field_simp [hk, hLn.ne', han.ne']

end CriticalTrees.Cauchy
