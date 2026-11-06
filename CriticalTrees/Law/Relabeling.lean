module

public import CriticalTrees.Law.LabelingStatistics
public import CriticalTrees.Tree.Compression

/-! # Exchangeability of the genuinely uniformly labelled tree -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CriticalTrees.Law

theorem labeledTreeLaw_singleton_relabel (μ : PMF ℕ) {n : ℕ}
    (T : LabeledTree n) (σ : Equiv.Perm (Fin n)) :
    labeledTreeLaw μ n {T.relabel σ} = labeledTreeLaw μ n {T} := by
  rw [labeledTreeLaw_singleton, labeledTreeLaw_singleton]
  have hprod {α : Type} [CommMonoid α] (f : ℕ → α) :
      (∏ i : Fin n, f ((T.relabel σ).degree i)) = ∏ i : Fin n, f (T.degree i) := by
    symm
    exact Fintype.prod_equiv σ _ _ (fun i => by rw [T.degree_relabel σ i])
  rw [hprod Nat.factorial, hprod μ]

theorem map_labeledTreeLaw_relabel (μ : PMF ℕ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    Measure.map (fun T : LabeledTree n => T.relabel σ) (labeledTreeLaw μ n) =
      labeledTreeLaw μ n := by
  apply Measure.ext_of_singleton
  intro T
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton T)]
  have hpre : (fun S : LabeledTree n => S.relabel σ) ⁻¹' {T} =
      {T.relabel σ.symm} := by
    ext S
    change (S.relabel σ = T) ↔ S = T.relabel σ.symm
    constructor
    · intro h
      rw [← h]
      exact (S.relabel_symm_relabel σ).symm
    · rintro rfl
      simpa only [Equiv.symm_symm] using T.relabel_symm_relabel σ.symm
  rw [hpre, labeledTreeLaw_singleton_relabel]

end CriticalTrees.Law
