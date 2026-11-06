module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Real masses of actual finite iid integer sums -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CriticalTrees.Probability

noncomputable def integerSumMass (p : PMF ℤ) (n : ℕ) (k : ℤ) : ℝ :=
  ((Measure.pi (fun _ : Fin n => p.toMeasure)) {ω | ∑ i, ω i = k}).toReal

theorem integerSumMass_nonneg (p : PMF ℤ) (n : ℕ) (k : ℤ) :
    0 ≤ integerSumMass p n k := ENNReal.toReal_nonneg

end CriticalTrees.Probability
