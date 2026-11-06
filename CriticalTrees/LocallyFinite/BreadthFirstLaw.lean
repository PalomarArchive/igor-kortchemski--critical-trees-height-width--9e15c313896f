/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/BGW-Apache-2.0.txt.
-/
module

public import CriticalTrees.LocallyFinite.ExcursionLaw
public import CriticalTrees.Tree.BreadthFirstWeight

/-!
# Breadth-first coding under the genuine conditioned Bienaymé law

This adapts the atom and arbitrary-event proofs in `ExcursionLaw.lean` to the
actual FIFO encoder. The BFS decoder and offspring-product identity supply the
mathematical bridges; the law is the constructed locally finite Bienaymé law,
conditioned on its actual size event. Inadmissible sizes remain zero measures.
This is the conditional BFS excursion identity from `prop:GWRW`; stopped-path
and first-minimum Vervaat identities remain separate results.
-/

@[expose] public section

namespace CriticalTrees

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Decoding the code of a tree of size `n` to counts and re-encoding returns the code. -/
theorem stepWord_countsOfWord_breadthFirstIncrements {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    stepWord (countsOfWord n (PlaneForest.breadthFirstIncrements [t])) = (PlaneForest.breadthFirstIncrements [t]) :=
  stepWord_countsOfWord (by rw [PlaneTree.length_breadthFirstIncrements, ht])
    fun _ hx => PlaneForest.neg_one_le_breadthFirstIncrement hx

/-- **Excursion law, atoms.** The atom of the excursion law at the count vector of the code of a
tree `t` of size `n` is the atom of `t` in the size-conditioned law. -/
theorem cond_pi_countExcursions_singleton_breadthFirst_code (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (t : PlaneTree) (ht : t.size = n) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n] {countsOfWord n (PlaneForest.breadthFirstIncrements [t])} =
      (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent n] {t.toLocallyFinite} := by
  have hw := stepWord_countsOfWord_breadthFirstIncrements t ht
  have hmem : countsOfWord n (PlaneForest.breadthFirstIncrements [t]) ∈ countExcursions n := by
    rw [← stepWord_mem_excursions_iff, hw]
    exact ⟨PlaneTree.isTreeExcursion_breadthFirstIncrements t, by rw [PlaneTree.length_breadthFirstIncrements, ht]⟩
  rw [cond_pi_countExcursions_singleton, Set.indicator_of_mem hmem,
    ← walkWeight_stepWord (fun d => μ {d}), hw, PlaneTree.walkWeight_breadthFirstIncrements, pi_countExcursions,
    LocallyFinite.cond_sizeEvent_singleton, ite_eq_left ht]

/-- **Excursion law, law.** For every set `A` of count vectors, the excursion mass of `A` is the
expectation, over a tree `t` drawn from the size-conditioned law, of the indicator of `A` at the
count vector of the code of `t`: the code of the size-conditioned tree has the excursion law. -/
theorem cond_pi_countExcursions_apply_eq_tsum_breadthFirst (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (A : Set (Fin n → ℕ)) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n] A =
      ∑' t : {t : PlaneTree // t.size = n},
        (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent n] {t.1.toLocallyFinite} *
          Set.indicator A 1 (countsOfWord n (PlaneForest.breadthFirstIncrements [t.1])) := by
  set ν := (Measure.pi fun _ : Fin n => μ)[|countExcursions n] with hν
  set f : {t : PlaneTree // t.size = n} → (Fin n → ℕ) := fun t => countsOfWord n (PlaneForest.breadthFirstIncrements [t.1])
    with hf
  have hinj : Function.Injective f := fun t t' h => by
    have h' := congrArg stepWord h
    simp only [hf, stepWord_countsOfWord_breadthFirstIncrements _ t.2,
      stepWord_countsOfWord_breadthFirstIncrements _ t'.2] at h'
    exact Subtype.ext (PlaneTree.breadthFirstIncrements_injective h')
  have hrange : Function.support (Set.indicator A fun ω => ν {ω}) ⊆ Set.range f := by
    intro ω hω
    have hne : ν {ω} ≠ 0 := fun h => hω (by
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA, h]
      · rw [Set.indicator_of_notMem hA])
    have hmem : ω ∈ countExcursions n := by
      by_contra h
      apply hne
      rw [hν, cond_pi_countExcursions_singleton, Set.indicator_of_notMem h]
    obtain ⟨t, ht, -⟩ := (PlaneTree.isTreeExcursion_iff_existsUnique_breadthFirst (stepWord ω)).mp hmem
    have hsize : t.size = n := by
      rw [← PlaneTree.length_breadthFirstIncrements, ht]
      simp [stepWord]
    refine ⟨⟨t, hsize⟩, ?_⟩
    simp only [hf, ht, countsOfWord_stepWord]
  rw [← Measure.tsum_indicator_apply_singleton ν A (Set.to_countable _).measurableSet,
    ← hinj.tsum_eq hrange]
  refine tsum_congr fun t => ?_
  have hat : ν {f t} = (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent n]
      {t.1.toLocallyFinite} := cond_pi_countExcursions_singleton_breadthFirst_code μ t.1 t.2
  by_cases hA : f t ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (show countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]) ∈ A
      from hA), hat, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (show countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]) ∉ A
      from hA), mul_zero]

/-- Arbitrary walk-word events have the same excursion probability under BFS coding
of the genuine size-conditioned tree. -/
theorem cond_pi_countExcursions_word_event_breadthFirst
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (A : Set (List ℤ)) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n] (stepWord ⁻¹' A) =
      ∑' t : {t : PlaneTree // t.size = n},
        (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent n] {t.1.toLocallyFinite} *
          Set.indicator A 1 (PlaneForest.breadthFirstIncrements [t.1]) := by
  rw [cond_pi_countExcursions_apply_eq_tsum_breadthFirst]
  refine tsum_congr fun t => ?_
  have hpre : countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]) ∈ stepWord ⁻¹' A ↔
      PlaneForest.breadthFirstIncrements [t.1] ∈ A := by
    change stepWord (countsOfWord n (PlaneForest.breadthFirstIncrements [t.1])) ∈ A ↔ _
    rw [stepWord_countsOfWord_breadthFirstIncrements t.1 t.2]
  by_cases hA : PlaneForest.breadthFirstIncrements [t.1] ∈ A
  · rw [Set.indicator_of_mem (hpre.mpr hA), Set.indicator_of_mem hA]
    simp only [Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt hpre.mp hA), Set.indicator_of_notMem hA]

/-- DFS and BFS exploration count vectors have equal laws under actual size conditioning. -/
theorem conditioned_breadthFirst_depthFirst_count_events
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (A : Set (Fin n → ℕ)) :
    (∑' t : {t : PlaneTree // t.size = n},
      (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent n] {t.1.toLocallyFinite} *
        Set.indicator A 1 (countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]))) =
    ∑' t : {t : PlaneTree // t.size = n},
      (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent n] {t.1.toLocallyFinite} *
        Set.indicator A 1 (countsOfWord n t.1.increments) :=
  (cond_pi_countExcursions_apply_eq_tsum_breadthFirst μ A).symm.trans
    (cond_pi_countExcursions_apply_eq_tsum μ A)

end CriticalTrees
