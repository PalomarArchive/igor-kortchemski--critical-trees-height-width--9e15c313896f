module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-! # Counting one exceptional coordinate in an actual iid product -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.Probability

/-- The retained coordinates all lie in the specified set and have the exact sum. -/
def retainedSumEvent (m : ℕ) (s : Set ℕ) (b : ℕ) : Set (Fin m → ℕ) :=
  {ω | (∀ j, ω j ∈ s) ∧ ∑ j, ω j = b}

/-- Coordinate `i` is the exceptional value, with every other coordinate
retained in `s` and their sum fixed to `b`. -/
def uniqueExceptionEvent (m a b : ℕ) (s : Set ℕ) (i : Fin (m + 1)) :
    Set (Fin (m + 1) → ℕ) :=
  {ω | ω i = a ∧ (∀ j : Fin m, ω (i.succAbove j) ∈ s) ∧
    ∑ j : Fin m, ω (i.succAbove j) = b}

/-- Separating the actual exceptional coordinate factors its mass exactly.
This uses the genuine iid product reindexing, not an exchangeability premise. -/
theorem uniqueExceptionEvent_measure (p : PMF ℕ) (m a b : ℕ) (s : Set ℕ)
    (i : Fin (m + 1)) :
    (Measure.pi (fun _ : Fin (m + 1) => p.toMeasure)) (uniqueExceptionEvent m a b s i) =
      p a * (Measure.pi (fun _ : Fin m => p.toMeasure)) (retainedSumEvent m s b) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ) i
  have hevent : uniqueExceptionEvent m a b s i =
      e ⁻¹' (({a} : Set ℕ) ×ˢ retainedSumEvent m s b) := by
    rfl
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => p.toMeasure) i
  have hm : MeasurableSet (({a} : Set ℕ) ×ˢ retainedSumEvent m s b) :=
    (measurableSet_singleton a).prod (Set.to_countable _).measurableSet
  have h := congrArg (fun ν : Measure (ℕ × (Fin m → ℕ)) =>
    ν (({a} : Set ℕ) ×ˢ retainedSumEvent m s b)) hp.map_eq
  rw [Measure.map_apply hp.measurable hm, Measure.prod_prod] at h
  rw [hevent]
  simpa only [e, PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)] using h

theorem uniqueExceptionEvent_pairwiseDisjoint (m a b : ℕ) (s : Set ℕ) (ha : a ∉ s) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (m + 1)))) (uniqueExceptionEvent m a b s) := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro ω hωi hωj
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  exact ha (by simpa only [hk, hωj.1] using hωi.2.1 k)

/-- The disjoint exceptional-coordinate events are contained in the required
total-sum event, including the boundary case of no retained coordinates. -/
theorem uniqueExceptionEvent_union_subset (m a b : ℕ) (s : Set ℕ) :
    (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), uniqueExceptionEvent m a b s i) ⊆
      {ω : Fin (m + 1) → ℕ | ∑ i, ω i = a + b} := by
  intro ω hω
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
  obtain ⟨_, hωi⟩ := Set.mem_iUnion.mp hi
  change ∑ j, ω j = a + b
  rw [Fin.sum_univ_succAbove ω i, hωi.1, hωi.2.2]

/-- Generic iid unique-exception counting bound. All positions contribute the
same proved product mass and the events are genuinely pairwise disjoint. -/
theorem iid_unique_exception_bound (p : PMF ℕ) (m a b : ℕ) (s : Set ℕ) (ha : a ∉ s) :
    ((m + 1 : ℕ) : ℝ≥0∞) * p a *
        (Measure.pi (fun _ : Fin m => p.toMeasure))
          {ω | (∀ i, ω i ∈ s) ∧ ∑ i, ω i = b} ≤
      (Measure.pi (fun _ : Fin (m + 1) => p.toMeasure)) {ω | ∑ i, ω i = a + b} := by
  calc
    _ = ∑ i : Fin (m + 1),
        (Measure.pi (fun _ : Fin (m + 1) => p.toMeasure)) (uniqueExceptionEvent m a b s i) := by
      simp only [uniqueExceptionEvent_measure, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_assoc _ _ _
    _ = (Measure.pi (fun _ : Fin (m + 1) => p.toMeasure))
        (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), uniqueExceptionEvent m a b s i) :=
      (measure_biUnion_finset (uniqueExceptionEvent_pairwiseDisjoint m a b s ha)
        (fun _ _ => (Set.to_countable _).measurableSet)).symm
    _ ≤ _ := measure_mono (uniqueExceptionEvent_union_subset m a b s)

end CriticalTrees.Probability
