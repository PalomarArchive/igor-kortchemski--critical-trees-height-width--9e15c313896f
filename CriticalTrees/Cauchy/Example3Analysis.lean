module

public import CriticalTrees.Cauchy.ExamplesAnalysis
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SumIntegralComparisons

/-! # Stretched exponential profiles for the third Cauchy example

The two comparison functions retain the coefficient printed in the source.
Their constants and powers differ from the two printed scale equivalents (R7).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

noncomputable def example3Coefficient (β x : ℝ) : ℝ :=
  ((1 - β) / β) * (Real.log x) ^ (-β) * Real.exp (-(Real.log x) ^ β)

noncomputable def example3Residual (β x : ℝ) : ℝ :=
  ((1 - β) / β ^ 2) * (Real.log x) ^ (1 - 2 * β) * Real.exp (-(Real.log x) ^ β)

noncomputable def example3Scale (β x : ℝ) : ℝ :=
  (β / (1 - β)) * (Real.log x) ^ β * Real.exp ((Real.log x) ^ β)

/-- Every power is absorbed by a stretched exponential. -/
theorem rpow_mul_exp_neg_rpow_tendsto_zero {β : ℝ} (hβ : 0 < β) (p : ℝ) :
    Tendsto (fun u : ℝ => u ^ p * Real.exp (-u ^ β)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / β) 1 zero_lt_one).comp
    (tendsto_rpow_atTop hβ)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  simp only [Function.comp_def, neg_mul, one_mul]
  rw [← Real.rpow_mul hu.le, mul_div_cancel₀ _ hβ.ne']

theorem example3Residual_tendsto_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (example3Residual β) atTop (𝓝 0) := by
  unfold example3Residual
  simpa only [mul_assoc, mul_zero, Function.comp_def] using
    ((rpow_mul_exp_neg_rpow_tendsto_zero hβ (1 - 2 * β)).comp
      Real.tendsto_log_atTop).const_mul ((1 - β) / β ^ 2)

theorem example3Residual_pos {β x : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hx : 1 < x) :
    0 < example3Residual β x :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr hβ1) (sq_pos_of_pos hβ))
    (Real.rpow_pos_of_pos (Real.log_pos hx) _)) (Real.exp_pos _)

theorem example3Coefficient_pos {β x : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hx : 1 < x) :
    0 < example3Coefficient β x :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr hβ1) hβ)
    (Real.rpow_pos_of_pos (Real.log_pos hx) _)) (Real.exp_pos _)

/-- The derivative of the unnormalized corrected residual, in logarithmic
coordinates. Keeping the factorized derivative makes its leading term explicit. -/
theorem hasDerivAt_rpow_mul_exp_neg_rpow {β p u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => v ^ p * Real.exp (-v ^ β))
      ((p * u ^ (p - 1) - β * u ^ (p + β - 1)) * Real.exp (-u ^ β)) u := by
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).mul
    ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.ne')).neg.exp)
  convert hd using 1
  rw [show p + β - 1 = p + (β - 1) by ring, Real.rpow_add hu]
  simp only [Pi.neg_apply]
  ring

theorem integrableOn_example3Density {β a : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (ha : 1 < a) :
    IntegrableOn (fun x : ℝ => example3Coefficient β x / x) (Set.Ioi a) := by
  have hi : IntegrableOn (fun u : ℝ => ((1 - β) / β) * (u ^ (-β) * Real.exp (-u ^ β))) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow (p := β) (s := -β)
    (by linarith) hβ).const_mul ((1 - β) / β)
  have hi' := hi.mono_set (Set.Ioi_subset_Ioi (Real.log_pos ha).le)
  have h := (integrableOn_comp_log_Ioi
    (fun u : ℝ => ((1 - β) / β) * (u ^ (-β) * Real.exp (-u ^ β)))
    (zero_lt_one.trans ha)).mpr hi'
  simpa only [example3Coefficient, smul_eq_mul, div_eq_mul_inv, mul_assoc,
    mul_comm, mul_left_comm] using h

theorem antitoneOn_example3Density {β a : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (ha : 1 < a) :
    AntitoneOn (fun x : ℝ => example3Coefficient β x / x) (Set.Ici a) := by
  intro x hx y hy hxy
  have hx1 := ha.trans_le hx
  have hy1 := ha.trans_le hy
  have hl := Real.log_le_log (zero_lt_one.trans hx1) hxy
  have hp := Real.rpow_le_rpow_of_nonpos (Real.log_pos hx1) hl (neg_nonpos.mpr hβ.le)
  have he : Real.exp (-(Real.log y) ^ β) ≤ Real.exp (-(Real.log x) ^ β) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (Real.log_pos hx1).le hl hβ.le))
  apply div_le_div₀ (le_of_lt (example3Coefficient_pos hβ hβ1 hx1)) ?_
    (zero_lt_one.trans hx1) hxy
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp (div_pos (sub_pos.mpr hβ1) hβ).le)
    he (Real.exp_pos _).le (mul_nonneg (div_pos (sub_pos.mpr hβ1) hβ).le
      (Real.rpow_nonneg (Real.log_pos hx1).le _))

theorem summable_example3Density {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Summable (fun n : ℕ => example3Coefficient β n / (n : ℝ)) := by
  apply AntitoneOn.summable_of_integrableOn_Ioi (N := 2)
    (antitoneOn_example3Density hβ hβ1 (by norm_num))
    (integrableOn_example3Density hβ hβ1 (by norm_num))
  intro x hx
  exact (div_pos (example3Coefficient_pos hβ hβ1 (lt_trans (by norm_num) hx))
    (lt_trans (by norm_num) hx)).le

/-- Differentiating an integrable continuous tail only uses regularity above
its cutoff. -/
theorem hasDerivAt_integral_Ioi_of_continuousOn {g : ℝ → ℝ} {a x : ℝ}
    (hi : IntegrableOn g (Set.Ioi a)) (hc : ContinuousOn g (Set.Ici a)) (hx : a < x) :
    HasDerivAt (fun u : ℝ => ∫ t in Set.Ioi u, g t) (-g x) x := by
  have hi' : IntervalIntegrable g volume a x :=
    (hc.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hx.le
  have hc' := hc.mono Set.Ioi_subset_Ici_self
  have hd := (intervalIntegral.integral_hasDerivAt_right hi'
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc' x hx)
    (hc'.continuousAt (isOpen_Ioi.mem_nhds hx))).const_sub (∫ t in Set.Ioi a, g t)
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with u hu
  have he := intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Set.Ioi_subset_Ioi hu.le))
  linarith

/-- The corrected tail primitive has density `u^(-β) exp(-u^β)` to first order. -/
theorem hasDerivAt_stretchedTail {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => (1 / β) * v ^ (1 - 2 * β) * Real.exp (-v ^ β))
      (-(u ^ (-β) * Real.exp (-u ^ β)) *
        (1 - ((1 - 2 * β) / β) * u ^ (-β))) u := by
  have hd := (hasDerivAt_rpow_mul_exp_neg_rpow (β := β) (p := 1 - 2 * β) hu).const_mul (1 / β)
  convert hd using 1
  · funext v
    ring
  · rw [show 1 - 2 * β - 1 = -β + -β by ring, Real.rpow_add hu,
      show 1 - 2 * β + β - 1 = -β by ring]
    field_simp
    ring

/-- The tail integral in logarithmic coordinates. -/
theorem stretchedExponential_tail_integral_tendsto {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun u : ℝ => (∫ v in Set.Ioi u, v ^ (-β) * Real.exp (-v ^ β)) /
      ((1 / β) * u ^ (1 - 2 * β) * Real.exp (-u ^ β))) atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun u => u ^ (-β) * Real.exp (-u ^ β)
  let q : ℝ → ℝ := fun u => 1 - ((1 - 2 * β) / β) * u ^ (-β)
  have hq : Tendsto q atTop (𝓝 1) := by
    simpa only [q, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_rpow_neg_atTop hβ).const_mul ((1 - 2 * β) / β))
  have hg : ∀ u : ℝ, 0 < u → 0 < g u := fun u hu =>
    mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)
  have hi := integrableOn_rpow_mul_exp_neg_rpow (p := β) (s := -β) (by linarith) hβ
  have hc : ContinuousOn g (Set.Ici 1) := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu)
    exact ((Real.hasDerivAt_rpow_const (p := -β) (Or.inl hu0)).continuousAt.mul
      (Real.continuous_exp.continuousAt.comp
        ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hu0)).continuousAt.neg))).continuousWithinAt
  have hdiv : Tendsto (fun u : ℝ => (-g u) / (-g u * q u)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).div hq one_ne_zero
    simp only [one_div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    change 1 / q u = (-g u) / (-g u * q u)
    field_simp [(hg u hu).ne']
  apply HasDerivAt.lhopital_zero_atTop (f' := fun u => -g u)
    (g' := fun u => -g u * q u) ?_ ?_ ?_ (tendsto_integral_Ioi_zero tendsto_id) ?_ hdiv
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    exact hasDerivAt_integral_Ioi_of_continuousOn
      (hi.mono_set (Set.Ioi_subset_Ioi zero_le_one)) hc hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact hasDerivAt_stretchedTail hβ hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hq.eventually_ne one_ne_zero] with u hu hqu
    exact mul_ne_zero (neg_ne_zero.mpr (hg u hu).ne') hqu
  · simpa only [mul_assoc, mul_zero] using
      (rpow_mul_exp_neg_rpow_tendsto_zero hβ (1 - 2 * β)).const_mul (1 / β)

end CriticalTrees.Cauchy
