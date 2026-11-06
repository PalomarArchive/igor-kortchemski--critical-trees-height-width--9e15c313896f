module

public import CriticalTrees.Law.DegreeMultiset
public import CriticalTrees.Walk.Path
public import CriticalTrees.LocallyFinite.BreadthFirstLaw

/-!
# The conditional exploration identity for the public finite tree law

This is the all-events form of source `eq:condition_identity`. Both orders use
the actual size-conditioned product law and the same conditional bridge Vervaat
image. The cumulative-path corollaries preserve the initial and terminal values.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalTrees.Law

private theorem constructed_atom_eq_weight (μ : PMF ℕ) {n : ℕ}
    (t : {t : PlaneTree // t.size = n}) :
    (LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.sizeEvent n]
        {t.val.toLocallyFinite} = t.val.weight μ / sizeMass μ n := by
  have hμ : (fun d : ℕ => μ.toMeasure {d}) = μ := by
    funext d
    exact μ.toMeasure_apply_singleton d (measurableSet_singleton d)
  rw [LocallyFinite.cond_sizeEvent_singleton, ite_eq_left t.property,
    ← sizeMass_eq_bienayme, hμ]

/-- The DFS code of the public conditioned tree equals the Vervaat bridge law. -/
theorem sizeLaw_dfs_vervaat (μ : PMF ℕ) (n : ℕ) (A : Set (List ℤ)) :
    sizeLaw μ n {t : PlaneTree | t.increments ∈ A} =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n] (vervaatEvent n A) := by
  rw [sizeLaw_apply_eq_tsum_size, cond_bridge_vervaat_eq_excursion,
    cond_pi_countExcursions_word_event]
  apply tsum_congr
  intro t
  rw [constructed_atom_eq_weight]
  rfl

/-- The BFS code of the public conditioned tree equals the same Vervaat bridge law. -/
theorem sizeLaw_bfs_vervaat (μ : PMF ℕ) (n : ℕ) (A : Set (List ℤ)) :
    sizeLaw μ n {t : PlaneTree | PlaneForest.breadthFirstIncrements [t] ∈ A} =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n] (vervaatEvent n A) := by
  rw [sizeLaw_apply_eq_tsum_size, cond_bridge_vervaat_eq_excursion,
    cond_pi_countExcursions_word_event_breadthFirst]
  apply tsum_congr
  intro t
  rw [constructed_atom_eq_weight]
  rfl

/-- Source conditional identity for cumulative DFS paths. -/
theorem sizeLaw_dfsPath_vervaat (μ : PMF ℕ) (n : ℕ) (A : Set (List ℤ)) :
    sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A} =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]
        (vervaatEvent n (cumulativePath ⁻¹' A)) :=
  sizeLaw_dfs_vervaat μ n (cumulativePath ⁻¹' A)

/-- Source conditional identity for cumulative BFS paths. -/
theorem sizeLaw_bfsPath_vervaat (μ : PMF ℕ) (n : ℕ) (A : Set (List ℤ)) :
    sizeLaw μ n {t : PlaneTree | t.bfsPath ∈ A} =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]
        (vervaatEvent n (cumulativePath ⁻¹' A)) :=
  sizeLaw_bfs_vervaat μ n (cumulativePath ⁻¹' A)

end CriticalTrees.Law
