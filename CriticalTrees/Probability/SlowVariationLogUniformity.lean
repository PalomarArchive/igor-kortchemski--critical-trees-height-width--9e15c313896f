module

public import CriticalTrees.Probability.FixedShiftUniformity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Logarithmic compact uniformity for measurable slow variation

The ratio-limit assumption is explicit. No monotonicity, uniform convergence,
or Potter bound is built into it. The proof uses the verified measurable
moving-shift argument through the logarithmic change of variables.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem log_exp_fixed_shift_tendsto_zero {L : ℝ → ℝ}
    (hL : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => L (a * x) / L x) atTop (𝓝 1)) (v : ℝ) :
    Tendsto (fun t => Real.log (L (Real.exp (t + v))) - Real.log (L (Real.exp t)))
      atTop (𝓝 0) := by
  have hr : Tendsto (fun t => L (Real.exp v * Real.exp t) / L (Real.exp t))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def] using (hL (Real.exp v) (Real.exp_pos v)).comp Real.tendsto_exp_atTop
  have hl : Tendsto (fun t => Real.log (L (Real.exp v * Real.exp t) / L (Real.exp t)))
      atTop (𝓝 0) := by
    simpa only [Real.log_one] using hr.log one_ne_zero
  apply hl.congr'
  filter_upwards [hr.eventually_ne one_ne_zero] with t ht
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp ht
  rw [Real.exp_add, mul_comm (Real.exp t) (Real.exp v), Real.log_div ha hb]

theorem eventually_uniform_log_exp_ratio {L : ℝ → ℝ} (hmeas : Measurable L)
    (hL : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => L (a * x) / L x) atTop (𝓝 1))
    {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ v ∈ K,
      |Real.log (L (Real.exp (t + v))) - Real.log (L (Real.exp t))| < ε :=
  eventually_uniform_shift_zero
    (Real.measurable_log.comp (hmeas.comp Real.measurable_exp))
    (log_exp_fixed_shift_tendsto_zero hL) hK hε

end CriticalTrees.Probability
