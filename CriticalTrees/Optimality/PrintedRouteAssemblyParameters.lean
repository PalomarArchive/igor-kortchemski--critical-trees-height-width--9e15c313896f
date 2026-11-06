module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Eventual square-root thresholds in the printed optimality argument

Only eventual positivity is used. In particular `f` need not be monotone or
sublinear; the ceiling estimate used in the assembly has no small-tail cutoff.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Optimality

theorem printed_heightCeil_threshold (n : ℕ) (hn : 2 ≤ n) (g D : ℝ)
    (hg : 0 < g) (hD : (n : ℝ) / g < D) :
    2 * (Nat.ceil (2 * (n : ℝ) * Real.log n / D) : ℝ) + 1 <
      4 * g * Real.log n + 3 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hDpos : 0 < D := (div_pos hnpos hg).trans hD
  have hnD : (n : ℝ) / D < g := by
    apply (div_lt_iff₀ hDpos).mpr
    nlinarith only [(div_lt_iff₀ hg).mp hD]
  have hx : 0 ≤ 2 * (n : ℝ) * Real.log n / D := by positivity
  have hc := Nat.ceil_lt_add_one hx
  have hxupper : 2 * (n : ℝ) * Real.log n / D < 2 * g * Real.log n := by
    calc
      _ = (2 * Real.log n) * ((n : ℝ) / D) := by ring
      _ < (2 * Real.log n) * g := mul_lt_mul_of_pos_left hnD (by positivity)
      _ = _ := by ring
  linarith

/-- Eventual positivity and both threshold comparisons, with no monotonicity. -/
theorem printed_sqrt_parameters (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (m : ℕ → ℕ) (hm : StrictMono m) :
    ∀ᶠ i in atTop, 2 ≤ m i ∧ 0 < Real.sqrt (f (m i)) ∧
      4 * Real.sqrt (f (m i)) * Real.log (m i : ℝ) + 3 ≤
        f (m i) * Real.log (m i : ℝ) ∧
      (m i : ℝ) / f (m i) ≤ (m i : ℝ) / Real.sqrt (f (m i)) := by
  have hg := Real.tendsto_sqrt_atTop.comp (hf.comp hm.tendsto_atTop)
  have hlog := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm.tendsto_atTop)
  filter_upwards [hm.tendsto_atTop.eventually_ge_atTop 2,
    hg.eventually_ge_atTop 10, hlog.eventually_ge_atTop 1] with i hmi hgi hli
  change 10 ≤ Real.sqrt (f (m i)) at hgi
  change 1 ≤ Real.log (m i : ℝ) at hli
  have hfpos : 0 ≤ f (m i) := by
    by_contra h
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)] at hgi
    norm_num at hgi
  have hsq := Real.sq_sqrt hfpos
  have hgf : Real.sqrt (f (m i)) ≤ f (m i) := by nlinarith
  have hgap : 3 ≤ f (m i) - 4 * Real.sqrt (f (m i)) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hli (by linarith :
    0 ≤ f (m i) - 4 * Real.sqrt (f (m i)))
  refine ⟨hmi, by linarith, ?_, ?_⟩
  · nlinarith only [hgap, hmul]
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hgf

end CriticalTrees.Optimality
