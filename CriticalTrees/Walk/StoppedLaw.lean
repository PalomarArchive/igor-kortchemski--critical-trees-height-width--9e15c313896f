module

public import CriticalTrees.LocallyFinite.Normalization
public import CriticalTrees.LocallyFinite.WalkLaw
public import CriticalTrees.Tree.BreadthFirstWeight
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The walk of actual iid offspring counts, stopped at its first excursion

The probability space is the infinite product of the offspring law. Prefixes
read the first natural-indexed coordinates. The no-hit value is the empty word;
its probability will be proved zero in the critical/subcritical non-unary case.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace CriticalTrees.Walk

abbrev SampleSpace := ℕ → ℕ

/-- Actual independent offspring samples, indexed from zero. -/
noncomputable def sequenceLaw (μ : PMF ℕ) : Measure SampleSpace :=
  Measure.infinitePi (fun _ : ℕ => μ.toMeasure)

instance sequenceLaw_isProbability (μ : PMF ℕ) : IsProbabilityMeasure (sequenceLaw μ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => μ.toMeasure)))

/-- The first `n` offspring counts. -/
def prefixCounts (n : ℕ) (ω : SampleSpace) : Fin n → ℕ := fun i => ω i.val

/-- The first `n` increments `offspring - 1`, in the integers. -/
def prefixSteps (n : ℕ) (ω : SampleSpace) : List ℤ := stepWord (prefixCounts n ω)

/-- The prefix ends at -1 and all earlier partial sums are nonnegative. -/
def hitEvent (n : ℕ) : Set SampleSpace := {ω | IsTreeExcursion (prefixSteps n ω)}

/-- The stopped increment word; `[]` only when no excursion prefix exists. -/
noncomputable def firstPassageWord (ω : SampleSpace) : List ℤ := by
  classical
  exact if h : ∃ n, ω ∈ hitEvent n then prefixSteps (Nat.find h) ω else []

@[simp] theorem length_prefixSteps (n : ℕ) (ω : SampleSpace) :
    (prefixSteps n ω).length = n := by
  simp [prefixSteps, stepWord]

@[simp] theorem prefixSteps_zero (ω : SampleSpace) : prefixSteps 0 ω = [] := by
  simp [prefixSteps, stepWord]

@[simp] theorem hitEvent_zero : hitEvent 0 = ∅ := by
  ext ω
  simp [hitEvent, IsTreeExcursion]

/-- Prefix count observations are measurable cylinder observations. -/
theorem measurable_prefixCounts (n : ℕ) : Measurable (prefixCounts n) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

end CriticalTrees.Walk
