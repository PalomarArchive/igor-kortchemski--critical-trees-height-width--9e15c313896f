module

public import CriticalTrees.Law.LabelingLaw

/-! # Uniform labelling preserves the actual height distribution -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Law

theorem map_labeledTreeLaw_height (μ : PMF ℕ) (n : ℕ) :
    Measure.map LabeledTree.height (labeledTreeLaw μ n) =
      Measure.map PlaneTree.height (sizeLaw μ n) := by
  rw [labeledTreeLaw, Measure.map_map measurable_from_top measurable_from_top,
    ← map_labeledPlaneLaw_tree μ n,
    Measure.map_map measurable_from_top measurable_from_top]
  congr 1
  funext p
  exact p.forget_height

theorem labeledTreeLaw_height_event (μ : PMF ℕ) (n : ℕ) (A : Set ℕ) :
    labeledTreeLaw μ n {T | T.height ∈ A} = sizeLaw μ n {t | t.height ∈ A} := by
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have h := congrArg (fun ν : Measure ℕ => ν A) (map_labeledTreeLaw_height μ n)
  simpa only [Measure.map_apply measurable_from_top hA, Set.preimage] using h

end CriticalTrees.Law
