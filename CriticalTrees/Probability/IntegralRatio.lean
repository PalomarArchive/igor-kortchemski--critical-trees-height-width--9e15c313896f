module

public import CriticalTrees.StableTrees.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Ratios of cumulative integrals and asymptotic slow variation -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

/-- A function asymptotic to an eventually positive slowly varying function is
slowly varying. Positivity away from a bounded initial region is sufficient. -/
theorem slowlyVarying_of_ratio_tendsto_one_of_eventually_pos {f g : ℝ → ℝ}
    (hfpos : ∀ᶠ x : ℝ in atTop, 0 < f x) (hf : StableTrees.SlowlyVarying f)
    (hgf : Tendsto (fun x : ℝ => g x / f x) atTop (𝓝 1)) :
    StableTrees.SlowlyVarying g := by
  intro a ha
  have hscale : Tendsto (fun x : ℝ => a * x) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have hnum := hgf.comp hscale
  have hfactor : Tendsto (fun x : ℝ =>
      ((g (a * x) / f (a * x)) * (f (a * x) / f x)) / (g x / f x)) atTop (𝓝 1) := by
    have h := (hnum.mul (hf a ha)).div hgf (one_ne_zero : (1 : ℝ) ≠ 0)
    change Tendsto (fun x : ℝ =>
      ((g (a * x) / f (a * x)) * (f (a * x) / f x)) / (g x / f x))
      atTop (𝓝 ((1 : ℝ) * 1 / 1)) at h
    simpa only [one_mul, div_one] using h
  apply hfactor.congr'
  filter_upwards [hgf.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0), hfpos,
    hscale.eventually hfpos] with x hx hfx hfax
  have hg : g x ≠ 0 := (div_ne_zero_iff.mp hx).1
  field_simp [hfx.ne', hfax.ne', hg]

/-- If two densities have asymptotic ratio one, then so do their cumulative
integrals, provided the positive denominator integral diverges. -/
theorem intervalIntegral_div_intervalIntegral_tendsto_one {u v : ℝ → ℝ} {a : ℝ}
    (hu : ∀ ⦃b : ℝ⦄, a ≤ b → IntervalIntegrable u volume a b)
    (hv : ∀ ⦃b : ℝ⦄, a ≤ b → IntervalIntegrable v volume a b)
    (hvpos : ∀ x : ℝ, a ≤ x → 0 < v x)
    (hV : Tendsto (fun y : ℝ => ∫ x in a..y, v x) atTop atTop)
    (huv : Tendsto (fun x : ℝ => u x / v x) atTop (𝓝 1)) :
    Tendsto (fun y : ℝ => (∫ x in a..y, u x) / ∫ x in a..y, v x) atTop (𝓝 1) := by
  let U : ℝ → ℝ := fun y => ∫ x in a..y, u x
  let V : ℝ → ℝ := fun y => ∫ x in a..y, v x
  have hVpos : ∀ᶠ y : ℝ in atTop, 0 < V y := hV.eventually (eventually_gt_atTop 0)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let c : ℝ := (b + 1) / 2
    have hbc : b < c := by dsimp [c]; linarith
    have hc : c < 1 := by dsimp [c]; linarith
    have htail : ∀ᶠ x : ℝ in atTop, c < u x / v x :=
      huv.eventually (eventually_gt_nhds hc)
    obtain ⟨A, hA⟩ := eventually_atTop.1 (htail.and (eventually_ge_atTop a))
    have hAa : a ≤ A := (hA A le_rfl).2
    have hlim : Tendsto (fun y : ℝ => c + (U A - c * V A) / V y) atTop (𝓝 c) := by
      have h := (tendsto_const_nhds (x := c)).add
        ((tendsto_const_nhds (x := U A - c * V A)).div_atTop hV)
      simpa only [add_zero] using h
    filter_upwards [hlim.eventually (eventually_gt_nhds hbc), hVpos,
      eventually_gt_atTop A] with y hy hVy hAy
    apply hy.trans_le
    have hay : a ≤ y := hAa.trans hAy.le
    have hu_tail : IntervalIntegrable u volume A y := by
      apply (hu hay).mono_set
      rw [Set.uIcc_of_le hAy.le, Set.uIcc_of_le hay]
      exact Set.Icc_subset_Icc hAa le_rfl
    have hv_tail : IntervalIntegrable v volume A y := by
      apply (hv hay).mono_set
      rw [Set.uIcc_of_le hAy.le, Set.uIcc_of_le hay]
      exact Set.Icc_subset_Icc hAa le_rfl
    have hbound : c * (∫ x in A..y, v x) ≤ ∫ x in A..y, u x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hAy.le (hv_tail.const_mul c) hu_tail
      intro x hx
      exact ((lt_div_iff₀ (hvpos x (hAa.trans hx.1))).mp (hA x hx.1).1).le
    have hU : U A + (∫ x in A..y, u x) = U y :=
      intervalIntegral.integral_add_adjacent_intervals (hu hAa) hu_tail
    have hVadd : V A + (∫ x in A..y, v x) = V y :=
      intervalIntegral.integral_add_adjacent_intervals (hv hAa) hv_tail
    have hnum : U A + c * (V y - V A) ≤ U y := by
      dsimp [U, V] at hU hVadd ⊢
      nlinarith
    calc
      c + (U A - c * V A) / V y = (U A + c * (V y - V A)) / V y := by
        field_simp [hVy.ne']
        ring
      _ ≤ U y / V y := div_le_div_of_nonneg_right hnum hVy.le
  · intro b hb
    let c : ℝ := (b + 1) / 2
    have hcb : c < b := by dsimp [c]; linarith
    have hc : 1 < c := by dsimp [c]; linarith
    have htail : ∀ᶠ x : ℝ in atTop, u x / v x < c :=
      huv.eventually (eventually_lt_nhds hc)
    obtain ⟨A, hA⟩ := eventually_atTop.1 (htail.and (eventually_ge_atTop a))
    have hAa : a ≤ A := (hA A le_rfl).2
    have hlim : Tendsto (fun y : ℝ => c + (U A - c * V A) / V y) atTop (𝓝 c) := by
      have h := (tendsto_const_nhds (x := c)).add
        ((tendsto_const_nhds (x := U A - c * V A)).div_atTop hV)
      simpa only [add_zero] using h
    filter_upwards [hlim.eventually (eventually_lt_nhds hcb), hVpos,
      eventually_gt_atTop A] with y hy hVy hAy
    apply lt_of_le_of_lt _ hy
    have hay : a ≤ y := hAa.trans hAy.le
    have hu_tail : IntervalIntegrable u volume A y := by
      apply (hu hay).mono_set
      rw [Set.uIcc_of_le hAy.le, Set.uIcc_of_le hay]
      exact Set.Icc_subset_Icc hAa le_rfl
    have hv_tail : IntervalIntegrable v volume A y := by
      apply (hv hay).mono_set
      rw [Set.uIcc_of_le hAy.le, Set.uIcc_of_le hay]
      exact Set.Icc_subset_Icc hAa le_rfl
    have hbound : (∫ x in A..y, u x) ≤ c * ∫ x in A..y, v x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hAy.le hu_tail (hv_tail.const_mul c)
      intro x hx
      exact ((div_lt_iff₀ (hvpos x (hAa.trans hx.1))).mp (hA x hx.1).1).le
    have hU : U A + (∫ x in A..y, u x) = U y :=
      intervalIntegral.integral_add_adjacent_intervals (hu hAa) hu_tail
    have hVadd : V A + (∫ x in A..y, v x) = V y :=
      intervalIntegral.integral_add_adjacent_intervals (hv hAa) hv_tail
    have hnum : U y ≤ U A + c * (V y - V A) := by
      dsimp [U, V] at hU hVadd ⊢
      nlinarith
    calc
      U y / V y ≤ (U A + c * (V y - V A)) / V y :=
        div_le_div_of_nonneg_right hnum hVy.le
      _ = c + (U A - c * V A) / V y := by
        field_simp [hVy.ne']
        ring

end CriticalTrees.Probability
