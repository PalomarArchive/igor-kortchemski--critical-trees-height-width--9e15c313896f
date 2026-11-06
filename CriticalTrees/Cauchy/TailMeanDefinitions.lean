module

public import CriticalTrees.Cauchy.LocalCauchyDefinitions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The actual truncated first offspring moment

This is the expectation under the actual offspring PMF. Finiteness, its series
formula and asymptotics are separate theorems, not bundled assumptions.
-/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Cauchy

noncomputable def tailFirstMoment (μ : PMF ℕ) (x : ℝ) : ℝ :=
  ∫ k : ℕ, (if x ≤ (k : ℝ) then (k : ℝ) else 0) ∂μ.toMeasure

end CriticalTrees.Cauchy
