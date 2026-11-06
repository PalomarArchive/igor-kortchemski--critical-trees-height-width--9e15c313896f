module

public import CriticalTrees.Law.Relabeling
public import CriticalTrees.Probability.ExchangeableVectors

/-! # The full ordered degree-vector law after genuine uniform labelling -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CriticalTrees.Law

theorem labeled_degree_atom_eq_of_multiset_eq (μ : PMF ℕ) {n : ℕ}
    (f g : Fin n → ℕ)
    (h : (List.ofFn f : Multiset ℕ) = (List.ofFn g : Multiset ℕ)) :
    Measure.map LabeledTree.degree (labeledTreeLaw μ n) {f} =
      Measure.map LabeledTree.degree (labeledTreeLaw μ n) {g} := by
  obtain ⟨σ, hσ⟩ := Probability.exists_perm_of_vector_multiset_eq f g h
  have hset : {T : LabeledTree n | (T.relabel σ).degree = g} =
      {T : LabeledTree n | T.degree = f} := by
    ext T
    constructor
    · intro hT
      funext i
      have hi := congrFun hT (σ i)
      rw [T.degree_relabel σ i, hσ i] at hi
      exact hi
    · intro hT
      funext j
      obtain ⟨i, rfl⟩ := σ.surjective j
      rw [T.degree_relabel σ i, hT, hσ i]
  have heq := congrArg (fun ν : Measure (LabeledTree n) => ν {T | T.degree = g})
    (map_labeledTreeLaw_relabel μ n σ)
  rw [Measure.map_apply measurable_from_top (Set.to_countable _).measurableSet] at heq
  change labeledTreeLaw μ n {T | (T.relabel σ).degree = g} = _ at heq
  rw [hset] at heq
  simpa only [Measure.map_apply measurable_from_top (measurableSet_singleton _),
    Set.preimage, Set.mem_singleton_iff] using heq

theorem cond_iid_degree_atom_eq_of_multiset_eq (μ : PMF ℕ) {n : ℕ}
    (f g : Fin n → ℕ)
    (h : (List.ofFn f : Multiset ℕ) = (List.ofFn g : Multiset ℕ)) :
    (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n] {f} =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n] {g} := by
  classical
  obtain ⟨σ, hσ⟩ := Probability.exists_perm_of_vector_multiset_eq f g h
  have hsum : (∑ i : Fin n, f i) = ∑ i : Fin n, g i :=
    Fintype.sum_equiv σ _ _ (fun i => (hσ i).symm)
  have hprod : (∏ i : Fin n, μ.toMeasure {f i}) = ∏ i : Fin n, μ.toMeasure {g i} :=
    Fintype.prod_equiv σ _ _ (fun i => by rw [hσ i])
  have hb : f ∈ countBridges n ↔ g ∈ countBridges n := by
    change (∑ i : Fin n, f i) + 1 = n ↔ (∑ i : Fin n, g i) + 1 = n
    rw [hsum]
  rw [cond_pi_countBridges_singleton, cond_pi_countBridges_singleton]
  by_cases hf : f ∈ countBridges n
  · rw [Set.indicator_of_mem hf, Set.indicator_of_mem (hb.mp hf), hprod]
  · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem (mt hb.mpr hf)]

/-- The actual ordered labelled degrees are iid offspring conditioned on their
sum. The proof uses genuine label symmetry and the already proved multiset law;
it does not assume a Foata--Fuchs count or substitute DFS order for random labels. -/
theorem map_labeledTreeLaw_degree (μ : PMF ℕ) (n : ℕ) :
    Measure.map LabeledTree.degree (labeledTreeLaw μ n) =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n] := by
  apply Probability.eq_of_finite_fibers_of_constant_atoms _ _
    (fun f : Fin n → ℕ => (List.ofFn f : Multiset ℕ))
    Probability.finite_vector_multiset_fiber
    (labeled_degree_atom_eq_of_multiset_eq μ)
    (cond_iid_degree_atom_eq_of_multiset_eq μ)
  intro b
  rw [Measure.map_apply measurable_from_top (Set.to_countable _).measurableSet]
  exact labeledTreeLaw_degree_multiset_law μ n {b}

end CriticalTrees.Law
