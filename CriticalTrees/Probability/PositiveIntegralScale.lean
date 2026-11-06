module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Integrating a positive continuous function towards the unit endpoint -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- Continuity on `(0,1]` supplies every finite interval integral used below. -/
theorem intervalIntegrable_of_continuousOn_Ioc {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioc 0 1)) {a b : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hf.mono
  intro x hx
  exact ⟨(lt_min ha.1 hb.1).trans_le hx.1, hx.2.trans (max_le ha.2 hb.2)⟩

/-- A positive continuous density has a strictly decreasing upper-tail integral. -/
theorem strictAntiOn_integral_to_one {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioc 0 1))
    (hpos : ∀ x ∈ Set.Ioc 0 1, 0 < f x) :
    StrictAntiOn (fun s : ℝ => ∫ x in s..1, f x) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have hfc : ContinuousOn f (Set.Icc a b) := hf.mono fun x hx =>
    ⟨ha.1.trans_le hx.1, hx.2.trans hb.2⟩
  have hpositive : 0 < ∫ x in a..b, f x := by
    apply intervalIntegral.integral_pos hab hfc
    · intro x hx
      exact (hpos x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).le
    · exact ⟨a, ⟨le_rfl, hab.le⟩, hpos a ha⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ioc hf ha hb)
    (intervalIntegrable_of_continuousOn_Ioc hf hb ⟨zero_lt_one, le_rfl⟩)
  linarith

/-- The primitive is continuous on `(0,1]`; no integrability at zero is required. -/
theorem continuousOn_integral_to_one {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioc 0 1)) :
    ContinuousOn (fun s : ℝ => ∫ x in s..1, f x) (Set.Ioc 0 1) := by
  intro s hs
  have hhalf : s / 2 < s := by linarith [hs.1]
  have hhalfpos : 0 < s / 2 := half_pos hs.1
  have hhalfle : s / 2 ≤ 1 := by linarith [hs.2]
  have hfc : ContinuousOn f (Set.Icc (s / 2) 1) := hf.mono fun x hx =>
    ⟨hhalfpos.trans_le hx.1, hx.2⟩
  have hint : IntegrableOn f (Set.uIcc (s / 2) 1) volume := by
    rw [Set.uIcc_of_le hhalfle]
    exact hfc.integrableOn_Icc
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hint
  apply (hcont s (show s ∈ Set.uIcc (s / 2) 1 by
    rw [Set.uIcc_of_le hhalfle]
    exact ⟨hhalf.le, hs.2⟩)).mono_of_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hhalf),
    self_mem_nhdsWithin] with x hxl hx
  rw [Set.uIcc_of_le hhalfle]
  exact ⟨hxl.le, hx.2⟩

end CriticalTrees.Probability
