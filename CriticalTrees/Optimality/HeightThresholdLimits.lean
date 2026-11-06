module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

import Mathlib.Tactic

/-! # Eventual real thresholds along an increasing size subsequence -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Optimality

theorem eventually_height_threshold_parameters (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (m : ℕ → ℕ) (hm : StrictMono m) :
    ∀ᶠ i : ℕ in atTop,
      2 ≤ m i ∧ 0 < f (m i) / 16 ∧
        6 * (f (m i) / 16) * Real.log (m i : ℝ) + 3 ≤
          f (m i) * Real.log (m i : ℝ) := by
  have hmTop : Tendsto m atTop atTop := hm.tendsto_atTop
  have hfTop : Tendsto (fun i => f (m i)) atTop atTop := hf.comp hmTop
  have hmReal : Tendsto (fun i => (m i : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hmTop
  have hlog : Tendsto (fun i => Real.log (m i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hmReal
  filter_upwards [hmTop.eventually_ge_atTop 2, hfTop.eventually_ge_atTop 16,
    hlog.eventually_ge_atTop 1] with i hmi hfi hlogi
  have hprod : (16 : ℝ) ≤ f (m i) * Real.log (m i : ℝ) := by
    have hmul := mul_le_mul hfi hlogi (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 0 ≤ f (m i))
    simpa only [mul_one] using hmul
  refine ⟨hmi, div_pos (by linarith) (by norm_num), ?_⟩
  nlinarith only [hprod]

theorem eventually_height_degree_threshold_le (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (m : ℕ → ℕ) (hm : StrictMono m) :
    ∀ᶠ i : ℕ in atTop,
      (m i : ℝ) / f (m i) ≤ (m i : ℝ) / (f (m i) / 16) := by
  filter_upwards [eventually_height_threshold_parameters f hf m hm] with i hi
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hi.2.1 (by linarith [hi.2.1])

end CriticalTrees.Optimality
