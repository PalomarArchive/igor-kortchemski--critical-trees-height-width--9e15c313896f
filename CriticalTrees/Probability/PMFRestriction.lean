module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Conditioning a countable PMF on its actual support restriction -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.Probability

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem pmf_restriction_mass_ne_zero (p : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ p.support) : p.toMeasure s ≠ 0 := by
  intro hz
  obtain ⟨a, has, hap⟩ := h
  exact Set.disjoint_left.mp ((p.toMeasure_apply_eq_zero_iff s.to_countable.measurableSet).mp hz) hap has

theorem pmf_filter_toMeasure (p : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ p.support) :
    (p.filter s h).toMeasure = ProbabilityTheory.cond p.toMeasure s := by
  classical
  apply Measure.ext_of_singleton
  intro a
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.filter_apply,
    ProbabilityTheory.cond_apply s.to_countable.measurableSet,
    ← p.toMeasure_apply s.to_countable.measurableSet]
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, Set.inter_singleton_of_mem ha,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact mul_comm _ _
  · simp [ha, Set.inter_singleton_eq_empty.mpr ha]

/-- Multiplying the normalized atom by the retained mass recovers the original
atom on the restriction set, and zero outside it. -/
theorem pmf_filter_atom_mul_mass (p : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ p.support) (a : α) :
    (p.filter s h) a * p.toMeasure s = s.indicator p a := by
  rw [PMF.filter_apply, ← p.toMeasure_apply s.to_countable.measurableSet, mul_assoc,
    ENNReal.inv_mul_cancel (pmf_restriction_mass_ne_zero p s h) (measure_ne_top _ _), mul_one]

end CriticalTrees.Probability
