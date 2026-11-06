module

public import CriticalTrees.Law.LabelingLaw
public import CriticalTrees.Tree.VertexSum
public import CriticalTrees.Law.DegreeMultiset

/-! # Actual degree statistics after uniform labelling and plane forgetting -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CriticalTrees.Law

theorem map_labeledTreeLaw_degreeSum {α : Type*} [AddCommMonoid α]
    [MeasurableSpace α] (μ : PMF ℕ) (n : ℕ) (f : ℕ → α) :
    Measure.map (fun T : LabeledTree n => ∑ i : Fin n, f (T.degree i))
      (labeledTreeLaw μ n) =
    Measure.map (fun t : PlaneTree => (t.degrees.map f).sum) (sizeLaw μ n) := by
  rw [labeledTreeLaw, Measure.map_map measurable_from_top measurable_from_top,
    ← map_labeledPlaneLaw_tree μ n,
    Measure.map_map measurable_from_top measurable_from_top]
  congr 1
  funext p
  exact p.sum_degrees_eq_sum_forget_degree f |>.symm

theorem labeledTreeLaw_degree_multiset_law (μ : PMF ℕ) (n : ℕ)
    (A : Set (Multiset ℕ)) :
    labeledTreeLaw μ n {T | (List.ofFn T.degree : Multiset ℕ) ∈ A} =
      (ProbabilityTheory.cond (Measure.pi fun _ : Fin n => μ.toMeasure)
        (countBridges n)) {ω | (List.ofFn ω : Multiset ℕ) ∈ A} := by
  rw [← degree_multiset_law μ n A]
  rw [labeledTreeLaw, Measure.map_apply measurable_from_top
    (Set.to_countable _).measurableSet]
  rw [← map_labeledPlaneLaw_tree μ n,
    Measure.map_apply measurable_from_top (Set.to_countable _).measurableSet]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, LabeledPlaneTree.degree_multiset_eq]

end CriticalTrees.Law
