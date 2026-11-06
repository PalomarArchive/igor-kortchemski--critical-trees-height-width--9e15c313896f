module

public import CriticalTrees.StableTrees.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Transfer of ratio slow variation through asymptotic equivalence -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- A function asymptotic to a positive slowly varying function is slowly
varying. No measurability, monotonicity or additional estimate is assumed. -/
theorem slowlyVarying_of_ratio_tendsto_one {f g : ℝ → ℝ}
    (hfpos : ∀ x : ℝ, 0 < f x) (hf : StableTrees.SlowlyVarying f)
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
  filter_upwards [hgf.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)] with x hx
  have hg : g x ≠ 0 := (div_ne_zero_iff.mp hx).1
  field_simp [(hfpos x).ne', (hfpos (a * x)).ne', hg]

end CriticalTrees.Probability
