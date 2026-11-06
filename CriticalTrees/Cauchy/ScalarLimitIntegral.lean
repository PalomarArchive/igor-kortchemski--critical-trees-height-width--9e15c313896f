module

public import CriticalTrees.Probability.ExponentialTruncation
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! # The compensated Cauchy Laplace kernel -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The limiting compensated kernel for the printed truncation at one. -/
noncomputable def cauchyLaplaceKernel (lam x : ℝ) : ℝ :=
  (Real.exp (-lam * x) - 1 + if x ≤ 1 then lam * x else 0) / x ^ 2

private theorem integrable_log_exp :
    IntegrableOn (fun x : ℝ => Real.log x * Real.exp (-x)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  have hh := Real.eulerMascheroniConstant_eq_neg_integral_log
  have hp := Real.one_half_lt_eulerMascheroniConstant
  intro h
  rw [h] at hh
  linarith

/-- A scaled Gamma-derivative integral used to evaluate the Cauchy exponent. -/
theorem integral_log_mul_exp_neg {lam : ℝ} (hlam : 0 < lam) :
    (∫ x in Ioi (0 : ℝ), Real.log x * Real.exp (-lam * x)) =
      (-Real.eulerMascheroniConstant - Real.log lam) / lam := by
  have hscaled : IntegrableOn (fun x : ℝ =>
      Real.log (lam * x) * Real.exp (-(lam * x))) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.log x * Real.exp (-x)) 0 hlam).2
    simpa only [mul_zero] using integrable_log_exp
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-lam * x)) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
  have heq : (fun x : ℝ => Real.log x * Real.exp (-lam * x)) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => Real.log (lam * x) * Real.exp (-(lam * x)) -
        Real.log lam * Real.exp (-lam * x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.log_mul hlam.ne' (ne_of_gt hx)]
    rw [neg_mul]
    ring
  rw [integral_congr_ae heq, integral_sub hscaled (hexp.const_mul _),
    integral_comp_mul_left_Ioi (fun x : ℝ => Real.log x * Real.exp (-x)) 0 hlam,
    mul_zero, integral_const_mul]
  have hgamma : (∫ x in Ioi (0 : ℝ), Real.log x * Real.exp (-x)) =
      -Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_eq_neg_integral_log]
  rw [hgamma]
  have hexpi : (∫ x in Ioi (0 : ℝ), Real.exp (-lam * x)) = 1 / lam := by
    simpa only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] using
      integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
  rw [hexpi]
  simp only [smul_eq_mul]
  ring

theorem integrable_log_mul_exp_neg {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun x : ℝ => Real.log x * Real.exp (-lam * x)) (Ioi 0) := by
  have hscaled : IntegrableOn (fun x : ℝ =>
      Real.log (lam * x) * Real.exp (-(lam * x))) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.log x * Real.exp (-x)) 0 hlam).2
    simpa only [mul_zero] using integrable_log_exp
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-lam * x)) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
  apply (hscaled.sub (hexp.const_mul (Real.log lam))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  dsimp only [Pi.sub_apply]
  rw [Real.log_mul hlam.ne' (ne_of_gt hx)]
  rw [neg_mul]
  ring

private theorem exp_remainder_le_sq {u : ℝ} (hu : u ≤ 0) :
    Real.exp u - 1 - u ≤ u ^ 2 := by
  have hi : IntervalIntegrable (fun v : ℝ => (1 - v) * Real.exp (u * v)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hb : (∫ v : ℝ in 0..1, (1 - v) * Real.exp (u * v)) ≤ 1 := by
    calc
      _ ≤ ∫ _v : ℝ in 0..1, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num) hi (intervalIntegrable_const)
        intro v hv
        have he : Real.exp (u * v) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hu hv.1)
        calc
          (1 - v) * Real.exp (u * v) ≤ (1 - v) * 1 :=
            mul_le_mul_of_nonneg_left he (by linarith [hv.2])
          _ ≤ 1 := by linarith [hv.1]
      _ = 1 := by simp
  have he := Probability.exp_eq_linear_add_integral u
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg u)]

/-- The compensation removes the singularity at zero. -/
theorem cauchyLaplaceKernel_bound_small {lam x : ℝ} (hlam : 0 ≤ lam)
    (hx : 0 < x) (hx1 : x ≤ 1) : |cauchyLaplaceKernel lam x| ≤ lam ^ 2 := by
  have hu : -lam * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le
  have hlo := Real.add_one_le_exp (-lam * x)
  have hhi := exp_remainder_le_sq hu
  rw [cauchyLaplaceKernel, ite_eq_left hx1, abs_div, abs_of_nonneg (sq_nonneg x),
    abs_of_nonneg (by linarith : 0 ≤ Real.exp (-lam * x) - 1 + lam * x)]
  apply (div_le_iff₀ (sq_pos_of_pos hx)).2
  nlinarith

/-- At infinity, compensation is absent and the kernel is bounded by `x⁻²`. -/
theorem cauchyLaplaceKernel_bound_large {lam x : ℝ} (hlam : 0 ≤ lam)
    (hx : 1 < x) : |cauchyLaplaceKernel lam x| ≤ x ^ (-2 : ℝ) := by
  have hxp : 0 < x := zero_lt_one.trans hx
  have he : Real.exp (-lam * x) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hxp.le)
  rw [cauchyLaplaceKernel, ite_eq_right (not_le.mpr hx), add_zero, abs_div,
    abs_of_nonneg (sq_nonneg x), abs_of_nonpos (by linarith)]
  rw [Real.rpow_neg hxp.le, Real.rpow_two]
  apply (div_le_iff₀ (sq_pos_of_pos hxp)).2
  rw [inv_mul_cancel₀ (pow_ne_zero _ hxp.ne')]
  linarith [Real.exp_pos (-lam * x)]

/-- Absolute integrability of the limiting compensated Laplace kernel. -/
theorem integrable_cauchyLaplaceKernel {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (cauchyLaplaceKernel lam) (Ioi 0) := by
  have hm : Measurable (cauchyLaplaceKernel lam) := by
    unfold cauchyLaplaceKernel
    exact ((by fun_prop : Measurable (fun x : ℝ => Real.exp (-lam * x) - 1)).add
      ((measurable_const.mul measurable_id).ite measurableSet_Iic measurable_const)).div
        (by fun_prop)
  have hlo : IntegrableOn (cauchyLaplaceKernel lam) (Ioc 0 1) := by
    apply (integrableOn_const (C := lam ^ 2) (s := Ioc (0 : ℝ) 1)
      (by simp)).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact cauchyLaplaceKernel_bound_small hlam hx.1 hx.2
  have hhi : IntegrableOn (cauchyLaplaceKernel lam) (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact cauchyLaplaceKernel_bound_large hlam hx
  have hset : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
    · intro hx
      by_cases hx1 : x ≤ 1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr (lt_of_not_ge hx1)
  simpa only [hset] using hlo.union hhi

private noncomputable def lowPrimitive (lam x : ℝ) : ℝ :=
  dslope (fun t : ℝ => 1 - Real.exp (-lam * t)) 0 x * (1 + lam * (x * Real.log x))

private noncomputable def highPrimitive (lam x : ℝ) : ℝ :=
  (1 - Real.exp (-lam * x)) / x - lam * Real.exp (-lam * x) * Real.log x

private theorem lowPrimitive_eq (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    lowPrimitive lam x = (1 - Real.exp (-lam * x)) / x +
      lam * (1 - Real.exp (-lam * x)) * Real.log x := by
  rw [lowPrimitive, dslope_of_ne _ hx, slope_def_module]
  simp only [mul_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul]
  field_simp

private theorem continuous_lowPrimitive (lam : ℝ) : Continuous (lowPrimitive lam) := by
  have hd : Continuous (dslope (fun t : ℝ => 1 - Real.exp (-lam * t)) 0) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply continuousAt_dslope_same.mpr
      fun_prop
    · apply (continuousAt_dslope_of_ne hx).mpr
      fun_prop
  exact hd.mul (continuous_const.add (Real.continuous_mul_log.const_mul lam))

private theorem lowPrimitive_zero (lam : ℝ) : lowPrimitive lam 0 = lam := by
  have hd := (hasDerivAt_const (0 : ℝ) 1).sub
    (((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp)
  simp only [id_eq, mul_zero, Real.exp_zero, one_mul, zero_sub, mul_one, neg_neg] at hd
  simp only [lowPrimitive, dslope_same, zero_mul, mul_zero, add_zero, mul_one]
  exact hd.deriv

private theorem lowPrimitive_deriv (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lowPrimitive lam)
      ((Real.exp (-lam * x) - 1 + lam * x) / x ^ 2 +
        lam ^ 2 * (Real.log x * Real.exp (-lam * x))) x := by
  have he := ((hasDerivAt_id x).const_mul (-lam)).exp
  have hf := (hasDerivAt_const x 1).sub he
  have hd := (hf.div (hasDerivAt_id x) hx.ne').add
    (((hf.const_mul lam).mul (Real.hasDerivAt_log hx.ne')))
  have hd' : HasDerivAt (fun y : ℝ => (1 - Real.exp (-lam * y)) / y +
      lam * (1 - Real.exp (-lam * y)) * Real.log y)
      ((Real.exp (-lam * x) - 1 + lam * x) / x ^ 2 +
        lam ^ 2 * (Real.log x * Real.exp (-lam * x))) x := by
    apply hd.congr_deriv
    dsimp
    field_simp [hx.ne']
    ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx.ne'] with y hy
  exact lowPrimitive_eq lam hy

private theorem highPrimitive_deriv (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (highPrimitive lam)
      ((Real.exp (-lam * x) - 1) / x ^ 2 +
        lam ^ 2 * (Real.log x * Real.exp (-lam * x))) x := by
  have he := ((hasDerivAt_id x).const_mul (-lam)).exp
  have hf := (hasDerivAt_const x 1).sub he
  have hd := (hf.div (hasDerivAt_id x) hx.ne').sub
    ((he.const_mul lam).mul (Real.hasDerivAt_log hx.ne'))
  change HasDerivAt (highPrimitive lam) _ x at hd
  apply hd.congr_deriv
  dsimp
  field_simp [hx.ne']
  ring

private theorem highPrimitive_tendsto {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (highPrimitive lam) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-lam * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -lam < 0))
  have hfirst : Tendsto (fun x : ℝ => (1 - Real.exp (-lam * x)) / x) atTop (𝓝 0) :=
    (tendsto_const_nhds.sub he).div_atTop tendsto_id
  have hbound : Tendsto (fun x : ℝ => x * Real.exp (-lam * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lam hlam
  have hlog : Tendsto (fun x : ℝ => Real.exp (-lam * x) * Real.log x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hbound
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hx)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hh := Real.log_le_self hx.le
      nlinarith [mul_le_mul_of_nonneg_left hh (Real.exp_pos (-lam * x)).le]
  have hh := hfirst.sub (hlog.const_mul lam)
  change Tendsto (fun x : ℝ => (1 - Real.exp (-lam * x)) / x -
    lam * Real.exp (-lam * x) * Real.log x) atTop (𝓝 0)
  simpa only [mul_zero, sub_zero, mul_assoc] using hh

/-- The precise log-Laplace exponent associated with truncation at one. This
is the analytic normalization identity in finding R13. -/
theorem integral_cauchyLaplaceKernel {lam : ℝ} (hlam : 0 < lam) :
    (∫ x in Ioi (0 : ℝ), cauchyLaplaceKernel lam x) =
      lam * Real.log lam + (Real.eulerMascheroniConstant - 1) * lam := by
  let g : ℝ → ℝ := fun x => cauchyLaplaceKernel lam x +
    lam ^ 2 * (Real.log x * Real.exp (-lam * x))
  have hg : IntegrableOn g (Ioi 0) :=
    (integrable_cauchyLaplaceKernel hlam.le).add
      ((integrable_log_mul_exp_neg hlam).const_mul _)
  have hloint : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hg.mono_set Ioc_subset_Ioi_self
  have hlo : (∫ x in Ioc (0 : ℝ) 1, g x) = lowPrimitive lam 1 - lam := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1) (continuous_lowPrimitive lam).continuousOn
      (f' := g) (fun x hx => by
        simpa only [g, cauchyLaplaceKernel, ite_eq_left hx.2.le] using
          lowPrimitive_deriv lam hx.1) hloint
    simpa only [lowPrimitive_zero] using hf
  have hhi : (∫ x in Ioi (1 : ℝ), g x) = -highPrimitive lam 1 := by
    rw [← zero_sub (highPrimitive lam 1)]
    apply integral_Ioi_of_hasDerivAt_of_tendsto
      ((by unfold highPrimitive; fun_prop (disch := norm_num) :
        ContinuousAt (highPrimitive lam) 1).continuousWithinAt)
      _ (hg.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)))
      (highPrimitive_tendsto hlam)
    intro x hx
    simpa only [g, cauchyLaplaceKernel, ite_eq_right (not_le.mpr hx), add_zero] using
      highPrimitive_deriv lam (zero_lt_one.trans hx)
  have hsum : (∫ x in Ioi (0 : ℝ), g x) = -lam := by
    have hset : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
    rw [← hset, setIntegral_union (by
      apply Set.disjoint_left.mpr
      intro x hx hx'
      exact (not_lt.mpr hx.2) hx') measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self)
      (hg.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))), hlo, hhi]
    rw [lowPrimitive_eq lam one_ne_zero]
    simp [highPrimitive]
    ring
  change (∫ x in Ioi (0 : ℝ), cauchyLaplaceKernel lam x +
    lam ^ 2 * (Real.log x * Real.exp (-lam * x))) = -lam at hsum
  rw [integral_add (integrable_cauchyLaplaceKernel hlam.le)
    ((integrable_log_mul_exp_neg hlam).const_mul _), integral_const_mul,
    integral_log_mul_exp_neg hlam] at hsum
  have hne := hlam.ne'
  field_simp at hsum
  nlinarith

end CriticalTrees.Cauchy
