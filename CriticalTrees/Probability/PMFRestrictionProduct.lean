module

public import CriticalTrees.Probability.PMFRestriction

/-! # The exact normalization of iid samples restricted coordinatewise -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.Probability

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Restricting each of m iid coordinates retains exactly the mth power of
the original one-coordinate mass, times the genuine restricted iid law. -/
theorem restrict_iid_eq_mass_pow_smul (p : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ p.support) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => p.toMeasure)).restrict {ω | ∀ i, ω i ∈ s} =
      (p.toMeasure s)^m • Measure.pi (fun _ : Fin m => (p.filter s h).toMeasure) := by
  classical
  apply Measure.ext_of_singleton
  intro ω
  rw [Measure.restrict_apply (measurableSet_singleton _), Measure.smul_apply, smul_eq_mul,
    Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  by_cases hall : ∀ i : Fin m, ω i ∈ s
  · rw [Set.singleton_inter_of_mem (show ω ∈ {ω : Fin m → α | ∀ i, ω i ∈ s} from hall), Measure.pi_singleton]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hatom (i : Fin m) : p (ω i) = (p.filter s h) (ω i) * p.toMeasure s := by
      rw [pmf_filter_atom_mul_mass, Set.indicator_of_mem (hall i)]
    simp_rw [hatom]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_comm _ _
  · rw [Set.singleton_inter_of_notMem (show ω ∉ {ω : Fin m → α | ∀ i, ω i ∈ s} from hall), measure_empty]
    obtain ⟨i, hi⟩ := not_forall.mp hall
    have hz : (∏ j : Fin m, (p.filter s h) (ω j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (PMF.filter_apply_eq_zero_of_notMem h hi)
    rw [hz, mul_zero]

/-- Event form of the exact normalization identity. -/
theorem iid_restricted_event_eq (p : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ p.support) (m : ℕ) (A : Set (Fin m → α)) :
    (Measure.pi (fun _ : Fin m => p.toMeasure)) (A ∩ {ω | ∀ i, ω i ∈ s}) =
      (p.toMeasure s)^m * (Measure.pi (fun _ : Fin m => (p.filter s h).toMeasure)) A := by
  have heq := congrArg (fun ν : Measure (Fin m → α) => ν A)
    (restrict_iid_eq_mass_pow_smul p s h m)
  simpa only [Measure.restrict_apply A.to_countable.measurableSet,
    Measure.smul_apply, smul_eq_mul] using heq

end CriticalTrees.Probability
