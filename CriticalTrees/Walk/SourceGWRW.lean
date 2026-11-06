module

public import CriticalTrees.Walk.Path
public import CriticalTrees.Walk.ConditionalPrefix

/-!
# Source proposition: the Bienaymé exploration and stopped random walk

This combines both genuine stopped-path laws with the conditional identity on
the actual infinite iid probability space. Hitting at `n` is the first hit of
-1 by `hitEvent_iff_firstMinusOne`; the corrected Vervaat index is the earliest
global prefix minimum, including the terminal value.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalTrees

/-- Source `prop:GWRW` in full cumulative-path form, with actual infinite iid
conditioning in its last clause. Zero conditioning is handled canonically. -/
theorem source_GWRW (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (h0 : μ 0 ≠ 0) :
    (∀ A : Set (List ℤ),
      Walk.sequenceLaw μ {ω | Walk.stoppedPath ω ∈ A} =
        LocallyFinite.bienaymeLaw μ.toMeasure
          (PlaneTree.toLocallyFinite '' {t : PlaneTree | t.dfsPath ∈ A})) ∧
    (∀ A : Set (List ℤ),
      Walk.sequenceLaw μ {ω | Walk.stoppedPath ω ∈ A} =
        LocallyFinite.bienaymeLaw μ.toMeasure
          (PlaneTree.toLocallyFinite '' {t : PlaneTree | t.bfsPath ∈ A})) ∧
    (∀ n : ℕ, ∀ A : Set (List ℤ),
      (Walk.sequenceLaw μ)[|Walk.hitEvent n]
          {ω | cumulativePath (Walk.prefixSteps n ω) ∈ A} =
        (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]
          (vervaatEvent n (cumulativePath ⁻¹' A))) := by
  refine ⟨Walk.stopped_dfs_path_law μ hm h0, Walk.stopped_bfs_path_law μ hm h0, ?_⟩
  intro n A
  change (Walk.sequenceLaw μ)[|Walk.hitEvent n]
      {ω | Walk.prefixSteps n ω ∈ cumulativePath ⁻¹' A} = _
  rw [Walk.conditional_prefixSteps μ n (cumulativePath ⁻¹' A)]
  exact (cond_bridge_vervaat_path_eq_excursion μ.toMeasure n A).symm

end CriticalTrees
