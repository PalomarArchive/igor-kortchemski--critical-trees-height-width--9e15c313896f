module

public import CriticalTrees.Walk.FirstHit
public import CriticalTrees.Walk.VervaatLaw

/-!
# Exploration paths including their endpoints

The source records cumulative walk values, whereas the finite coding uses
increment words. `cumulativePath` includes the initial zero and the terminal
value. Its coordinate characterization proves the exact correspondence.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace CriticalTrees

/-- The cumulative walk, including both endpoints. -/
def cumulativePath (xs : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin (xs.length + 1) => (xs.take i.val).sum

@[simp] theorem length_cumulativePath (xs : List ℤ) :
    (cumulativePath xs).length = xs.length + 1 := by simp [cumulativePath]

theorem cumulativePath_getElem (xs : List ℤ) (i : ℕ) (hi : i < xs.length + 1) :
    (cumulativePath xs)[i]'(by simpa using hi) = (xs.take i).sum := by
  simp only [cumulativePath, List.getElem_ofFn]

@[simp] theorem cumulativePath_zero (xs : List ℤ) :
    (cumulativePath xs)[0]'(by simp) = 0 := by
  exact (cumulativePath_getElem xs 0 (by omega)).trans (by simp)

/-- The source exploration recurrence, with no omitted endpoint. -/
theorem cumulativePath_succ (xs : List ℤ) (i : ℕ) (hi : i < xs.length) :
    (cumulativePath xs)[i + 1]'(by simp; omega) =
      (cumulativePath xs)[i]'(by simp; omega) + xs[i] := by
  rw [cumulativePath_getElem xs (i + 1) (by omega), cumulativePath_getElem xs i (by omega)]
  exact List.sum_take_succ xs i hi

namespace PlaneTree

def dfsPath (t : PlaneTree) : List ℤ := cumulativePath t.increments

def bfsPath (t : PlaneTree) : List ℤ :=
  cumulativePath (PlaneForest.breadthFirstIncrements [t])

@[simp] theorem length_dfsPath (t : PlaneTree) : t.dfsPath.length = t.size + 1 := by
  simp only [dfsPath, length_cumulativePath, length_increments]

@[simp] theorem length_bfsPath (t : PlaneTree) : t.bfsPath.length = t.size + 1 := by
  simp only [bfsPath, length_cumulativePath, length_breadthFirstIncrements]

/-- The BFS cumulative path is the actual queue-length-minus-one process. -/
theorem bfsPath_getElem (t : PlaneTree) (i : ℕ) (hi : i ≤ t.size) :
    t.bfsPath[i]'(by simp; omega) = t.breadthFirstWalk i := by
  change (cumulativePath (PlaneForest.breadthFirstIncrements [t]))[i]'(by
    rw [length_cumulativePath, length_breadthFirstIncrements]
    omega) = _
  rw [cumulativePath_getElem _ i (by rw [length_breadthFirstIncrements]; omega)]
  exact (breadthFirstWalk_eq_sum t i hi).symm

end PlaneTree
namespace Walk

noncomputable def stoppedPath (ω : SampleSpace) : List ℤ := cumulativePath (firstPassageWord ω)

/-- DFS exploration paths have the actual iid-walk law stopped at its first hit. -/
theorem stopped_dfs_path_law (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (h0 : μ 0 ≠ 0)
    (A : Set (List ℤ)) :
    sequenceLaw μ {ω | stoppedPath ω ∈ A} =
      LocallyFinite.bienaymeLaw μ.toMeasure
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | t.dfsPath ∈ A}) := by
  exact stopped_dfs_law_of_zero_atom μ hm h0 (cumulativePath ⁻¹' A)

/-- BFS exploration paths have exactly the same genuine stopped iid-walk law. -/
theorem stopped_bfs_path_law (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (h0 : μ 0 ≠ 0)
    (A : Set (List ℤ)) :
    sequenceLaw μ {ω | stoppedPath ω ∈ A} =
      LocallyFinite.bienaymeLaw μ.toMeasure
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | t.bfsPath ∈ A}) := by
  exact stopped_bfs_law_of_zero_atom μ hm h0 (cumulativePath ⁻¹' A)

end Walk

/-- The conditional Vervaat identity in the source's cumulative-path coordinates. -/
theorem cond_bridge_vervaat_path_eq_excursion (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Set (List ℤ)) :
    ProbabilityTheory.cond (Measure.pi fun _ : Fin n => μ) (countBridges n)
        (vervaatEvent n (cumulativePath ⁻¹' A)) =
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => μ) (countExcursions n)
        ((cumulativePath ∘ stepWord) ⁻¹' A) :=
  cond_bridge_vervaat_eq_excursion μ n (cumulativePath ⁻¹' A)

/-- Source `prop:GWRW`, reconstructed with exact cumulative paths and actual
infinite iid samples: the two exploration laws and the conditional Vervaat law.
The corrected transform starts with the increment after the earliest minimum. -/
theorem exploration_walk_laws (μ : PMF ℕ)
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
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => μ.toMeasure)
          (countBridges n) (vervaatEvent n (cumulativePath ⁻¹' A)) =
        ProbabilityTheory.cond (Measure.pi fun _ : Fin n => μ.toMeasure)
          (countExcursions n) ((cumulativePath ∘ stepWord) ⁻¹' A)) :=
  ⟨Walk.stopped_dfs_path_law μ hm h0, Walk.stopped_bfs_path_law μ hm h0,
    cond_bridge_vervaat_path_eq_excursion μ.toMeasure⟩

end CriticalTrees
