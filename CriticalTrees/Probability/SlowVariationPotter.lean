module

public import CriticalTrees.Probability.SlowVariationLogUniformity
public import CriticalTrees.Probability.UniformShiftGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # A one-sided Potter bound without monotonicity

Compact logarithmic uniformity is chained across unit steps. The resulting
constant and cutoff are derived from the ratio-limit assumption.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem exists_slowlyVarying_potter_upper {L : ℝ → ℝ} (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun x => L (a * x) / L x) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ x y : ℝ, B ≤ x → x ≤ y →
      L y / L x ≤ C * (y / x) ^ ε := by
  have hu := eventually_uniform_log_exp_ratio hmeas hL (K := Set.Icc (0 : ℝ) 1)
    isCompact_Icc hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  let B := max 1 (max (Real.exp T) N)
  refine ⟨Real.exp ε, B, Real.exp_pos ε, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x y hx hxy
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hypos : 0 < y := hxpos.trans_le hxy
  have hxexp : Real.exp T ≤ x := (le_max_left (Real.exp T) N).trans
    ((le_max_right 1 (max (Real.exp T) N)).trans hx)
  have hxN : N ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hlocal : ∀ t : ℝ, T ≤ t → ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (L (Real.exp (t + v))) - Real.log (L (Real.exp t))| ≤ ε :=
    fun t ht v hv => (hT t ht v hv).le
  have hgrowth := abs_sub_le_linear_of_uniform_shift
    (h := fun t => Real.log (L (Real.exp t))) (x := Real.log x) (y := Real.log y) hε.le hlocal
    ((Real.le_log_iff_exp_le hxpos).mpr hxexp) (Real.log_le_log hxpos hxy)
  rw [Real.exp_log hypos, Real.exp_log hxpos] at hgrowth
  have hupper : Real.log (L y) - Real.log (L x) ≤ ε * (Real.log y - Real.log x + 1) :=
    (le_abs_self _).trans hgrowth
  calc
    L y / L x = Real.exp (Real.log (L y) - Real.log (L x)) := by
      rw [Real.exp_sub, Real.exp_log (hN y (hxN.trans hxy)), Real.exp_log (hN x hxN)]
    _ ≤ Real.exp (ε * (Real.log y - Real.log x + 1)) := Real.exp_le_exp.mpr hupper
    _ = Real.exp ε * (y / x) ^ ε := by
      rw [Real.rpow_def_of_pos (div_pos hypos hxpos), Real.log_div hypos.ne' hxpos.ne',
        ← Real.exp_add]
      congr 1
      ring

end CriticalTrees.Probability
