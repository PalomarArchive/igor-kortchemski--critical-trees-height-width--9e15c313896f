module

public import CriticalTrees.Probability.SlowVariationLogUniformity
import Mathlib.Tactic

/-! # Uniform convergence of measurable slowly varying ratios on compact factors -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem eventually_uniform_slowlyVarying_ratio {L : ℝ → ℝ} (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun x => L (a * x) / L x) atTop (𝓝 1))
    {a b : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ r ∈ Set.Icc a b, |L (r * x) / L x - 1| < ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp Real.continuous_exp.continuousAt ε hε
  have hu := eventually_uniform_log_exp_ratio hmeas hL
    (K := Set.Icc (Real.log a) (Real.log b)) isCompact_Icc hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  have hax : Tendsto (fun x : ℝ => a * x) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  filter_upwards [Real.tendsto_log_atTop.eventually hu, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop N, hax.eventually (eventually_ge_atTop N)] with x hx hx1 hxN haxN
  intro r hr
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hrpos : 0 < r := ha.trans_le hr.1
  have hbpos : 0 < b := hrpos.trans_le hr.2
  have hLx : 0 < L x := hN x hxN
  have hLrx : 0 < L (r * x) := hN (r * x)
    (haxN.trans (mul_le_mul_of_nonneg_right hr.1 hxpos.le))
  have hlogs := hx (Real.log r) ⟨Real.log_le_log ha hr.1, Real.log_le_log hrpos hr.2⟩
  rw [Real.exp_add, Real.exp_log hxpos, Real.exp_log hrpos,
    mul_comm x r] at hlogs
  have hexp := hd (show dist (Real.log (L (r * x)) - Real.log (L x)) (0 : ℝ) < δ by
    simpa only [Real.dist_eq, sub_zero] using hlogs)
  rw [Real.exp_sub, Real.exp_log hLrx, Real.exp_log hLx, Real.exp_zero] at hexp
  exact hexp

end CriticalTrees.Probability
