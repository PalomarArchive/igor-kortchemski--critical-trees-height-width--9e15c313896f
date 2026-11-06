module

public import CriticalTrees.Probability.FiniteFibers
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Multiset.Count

/-! # Finite permutation orbits of vectors and their multiset fibres -/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Probability

private theorem sum_indicator_list_eq_count (l : List ℕ) (a : ℕ) :
    (l.map (fun x => if x = a then 1 else 0)).sum = l.count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x = a <;> simp [hx, ih, Nat.add_comm]

theorem card_vector_fiber_eq_count {n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    Fintype.card {i : Fin n // f i = a} = (List.ofFn f).count a := by
  rw [Fintype.card_subtype]
  have h := sum_indicator_list_eq_count (List.ofFn f) a
  rw [List.map_ofFn, List.sum_ofFn] at h
  simpa only [Function.comp_def, Finset.sum_boole, Nat.cast_id] using h

/-- Equal multisets admit an actual permutation of their indexed occurrences. -/
theorem exists_perm_of_vector_multiset_eq {n : ℕ} (f g : Fin n → ℕ)
    (h : (List.ofFn f : Multiset ℕ) = (List.ofFn g : Multiset ℕ)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g (σ i) = f i := by
  classical
  have hcard (a : ℕ) :
      Fintype.card {i : Fin n // f i = a} = Fintype.card {i : Fin n // g i = a} := by
    rw [card_vector_fiber_eq_count, card_vector_fiber_eq_count]
    simpa only [Multiset.coe_count] using congrArg (Multiset.count a) h
  let e (a : ℕ) : {i : Fin n // f i = a} ≃ {i : Fin n // g i = a} :=
    Fintype.equivOfCardEq (hcard a)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem finite_vector_multiset_fiber {n : ℕ} (f : Fin n → ℕ) :
    {g : Fin n → ℕ | (List.ofFn g : Multiset ℕ) = (List.ofFn f : Multiset ℕ)}.Finite := by
  apply (Set.finite_range (fun σ : Equiv.Perm (Fin n) => f ∘ σ)).subset
  intro g hg
  obtain ⟨σ, hσ⟩ := exists_perm_of_vector_multiset_eq g f hg
  exact ⟨σ, funext hσ⟩

end CriticalTrees.Probability
