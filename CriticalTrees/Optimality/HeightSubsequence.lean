module

public import CriticalTrees.Optimality.HeightQuantitative
public import CriticalTrees.Law.SubsequenceLimsup
public import CriticalTrees.Tree.Geometry
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Simultaneous height and width limits from a large-degree subsequence -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace CriticalTrees.Optimality

theorem short_wide_subsequence_of_large_degree (μ : PMF ℕ) (m : ℕ → ℕ)
    (hm : StrictMono m) (hadm : ∀ i, Law.Admissible μ (m i)) (f g : ℕ → ℝ)
    (hparameters : ∀ᶠ i in atTop, 2 ≤ m i ∧ 0 < g (m i) ∧
      6 * g (m i) * Real.log (m i : ℝ) + 3 ≤ f (m i) * Real.log (m i : ℝ))
    (hwidth : ∀ᶠ i in atTop, (m i : ℝ) / f (m i) ≤ (m i : ℝ) / g (m i))
    (hdegree : Tendsto (fun i => (Law.sizeLaw μ (m i)
      {t : PlaneTree | (m i : ℝ) / g (m i) < (t.maxDegree : ℝ)}).toReal) atTop (𝓝 1)) :
    Tendsto (fun i => (Law.sizeLaw μ (m i)
      {t : PlaneTree | (t.height : ℝ) < f (m i) * Real.log (m i : ℝ)}).toReal) atTop (𝓝 1) ∧
    Tendsto (fun i => (Law.sizeLaw μ (m i)
      {t : PlaneTree | (m i : ℝ) / f (m i) < (t.width : ℝ)}).toReal) atTop (𝓝 1) := by
  have hinv : Tendsto (fun i => 1 / (m i : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hm.tendsto_atTop
  constructor
  · have hlower := hdegree.sub hinv
    simp only [sub_zero] at hlower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    · filter_upwards [hparameters] with i hi
      exact short_height_ge_large_degree_sub μ (m i) hi.1 (hadm i) (g (m i))
        (f (m i) * Real.log (m i : ℝ)) hi.2.1 hi.2.2
    · exact Eventually.of_forall fun i => Law.sizeLaw_real_le_one μ (m i) _
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hdegree tendsto_const_nhds
    · filter_upwards [hwidth] with i hi
      apply ENNReal.toReal_mono (Law.sizeLaw_apply_ne_top μ (m i) _)
      apply measure_mono
      intro t ht
      exact (hi.trans_lt ht).trans_le (by exact_mod_cast t.maxDegree_le_width)
    · exact Eventually.of_forall fun i => Law.sizeLaw_real_le_one μ (m i) _

end CriticalTrees.Optimality
