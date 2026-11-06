module

public import CriticalTrees.Cauchy.Example3Analysis
public import CriticalTrees.Cauchy.ExamplesExistenceLogPower
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Slow variation of the third example's coefficient -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- A function whose derivative tends to zero has vanishing fixed increments. -/
theorem fixed_increment_tendsto_zero_of_deriv {f d : ℝ → ℝ}
    (hd : ∀ᶠ x : ℝ in atTop, HasDerivAt f (d x) x)
    (hlim : Tendsto d atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun x : ℝ => f (x + c) - f x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / (|c| + 1) := div_pos hε (by positivity)
  have hn : ∀ᶠ x : ℝ in atTop, ‖d x‖ < ε / (|c| + 1) := by
    have hnlim : Tendsto (fun x => ‖d x‖) atTop (𝓝 0) := by simpa only [norm_zero] using hlim.norm
    exact hnlim.eventually_lt_const hδ
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hd.and hn)
  filter_upwards [eventually_ge_atTop (A + |c|)] with x hx
  have hxx : A ≤ x := by linarith [abs_nonneg c]
  have hxc : A ≤ x + c := by linarith [neg_abs_le c]
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u (hu : u ∈ Set.Ici A) => (hA u hu).1.hasDerivWithinAt)
    (fun u (hu : u ∈ Set.Ici A) => (hA u hu).2.le)
    (convex_Ici A) hxx hxc
  simp only [add_sub_cancel_left, Real.norm_eq_abs] at hb
  rw [dist_zero_right, Real.norm_eq_abs]
  apply hb.trans_lt
  calc
    ε / (|c| + 1) * |c| < ε / (|c| + 1) * (|c| + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity)

theorem rpow_fixed_increment_tendsto_zero {β : ℝ} (hβ1 : β < 1) (c : ℝ) :
    Tendsto (fun u : ℝ => (u + c) ^ β - u ^ β) atTop (𝓝 0) := by
  apply fixed_increment_tendsto_zero_of_deriv (f := fun u : ℝ => u ^ β) (d := fun u => β * u ^ (β - 1)) ?_ ?_ c
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  · simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).const_mul β

theorem example3Coefficient_measurable (β : ℝ) : Measurable (example3Coefficient β) := by
  unfold example3Coefficient
  exact (measurable_const.mul ((measurable_real_rpow_const (-β)).comp Real.measurable_log)).mul
    (Real.measurable_exp.comp (((measurable_real_rpow_const β).comp Real.measurable_log).neg))

theorem log_rpow_mul_exp_neg_log_rpow_slowlyVarying {β : ℝ} (hβ1 : β < 1) (p : ℝ) :
    StableTrees.SlowlyVarying (fun x : ℝ => (Real.log x) ^ p * Real.exp (-(Real.log x) ^ β)) := by
  intro c hc
  have hp := log_rpow_slowlyVarying p c hc
  have hd : Tendsto (fun x : ℝ => (Real.log (c * x)) ^ β - (Real.log x) ^ β)
      atTop (𝓝 0) := by
    apply ((rpow_fixed_increment_tendsto_zero hβ1 (Real.log c)).comp
      Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_def, Real.log_mul hc.ne' hx.ne', add_comm]
  have he : Tendsto (fun x : ℝ => Real.exp (-(Real.log (c * x)) ^ β) /
      Real.exp (-(Real.log x) ^ β)) atTop (𝓝 1) := by
    have hh := Real.continuous_exp.continuousAt.tendsto.comp hd.neg
    simp only [neg_zero, Real.exp_zero] at hh
    apply hh.congr'
    filter_upwards [] with x
    simp only [Function.comp_def]
    rw [← Real.exp_sub]
    congr 1
    ring
  have hh := hp.mul he
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [] with x
  exact div_mul_div_comm (α := ℝ) _ _ _ _

theorem example3Coefficient_slowlyVarying {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    StableTrees.SlowlyVarying (example3Coefficient β) := by
  intro c hc
  have hh := log_rpow_mul_exp_neg_log_rpow_slowlyVarying hβ1 (-β) c hc
  apply hh.congr'
  filter_upwards [] with x
  unfold example3Coefficient
  have hcβ : (1 - β) / β ≠ 0 := div_ne_zero (sub_ne_zero.mpr hβ1.ne') hβ.ne'
  rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ hcβ]

theorem example3Residual_measurable (β : ℝ) : Measurable (example3Residual β) := by
  unfold example3Residual
  exact (measurable_const.mul ((measurable_real_rpow_const (1 - 2 * β)).comp Real.measurable_log)).mul
    (Real.measurable_exp.comp (((measurable_real_rpow_const β).comp Real.measurable_log).neg))

theorem example3Residual_slowlyVarying {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    StableTrees.SlowlyVarying (example3Residual β) := by
  intro c hc
  have hh := log_rpow_mul_exp_neg_log_rpow_slowlyVarying hβ1 (1 - 2 * β) c hc
  apply hh.congr'
  filter_upwards [] with x
  unfold example3Residual
  have hcβ : (1 - β) / β ^ 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hβ1.ne') (pow_ne_zero _ hβ.ne')
  rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ hcβ]

end CriticalTrees.Cauchy
