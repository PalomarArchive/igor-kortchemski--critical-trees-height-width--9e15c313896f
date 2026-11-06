module

public import CriticalTrees.Walk.Path
public import CriticalTrees.Tree.Labeled

/-! # Explicit finite counterexamples to source displays -/

@[expose] public section
open scoped BigOperators
namespace CriticalTrees

/-- Source `cor:width_bound`'s exact Vervaat-maximum/range equality fails even
on the two-step tree excursion `(0,-1)`. Maxima/minima here are folds of the
actual cumulative paths, which include the initial zero. -/
theorem source_vervaat_range_equality_fails :
    ∃ n : ℕ, ∃ x : bridgeWords n,
      (cumulativePath (vervaatWord x)).foldl max 0 ≠
        (cumulativePath x.val).foldl max 0 - (cumulativePath x.val).foldl min 0 := by
  let x : bridgeWords 2 := ⟨[0, -1], by simp [bridgeWords]⟩
  have hexc : IsTreeExcursion x.val := by
    refine ⟨by simp [x], by simp [x], ?_⟩
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by simp [x] at hi; omega
    rcases hi' with rfl | rfl <;> simp [x]
  have hindex : (vervaatIndex x).val = 0 :=
    (exists_unique_rotate_isTreeExcursion x.property).unique
      ⟨(vervaatIndex x).isLt, isTreeExcursion_vervaatWord x⟩
      ⟨by decide, by simpa only [List.rotate_zero] using hexc⟩
  have hv : vervaatWord x = x.val := by
    simp only [vervaatWord, hindex, List.rotate_zero]
  refine ⟨2, x, ?_⟩
  rw [hv]
  change (cumulativePath ([0, -1] : List ℤ)).foldl max 0 ≠
    (cumulativePath ([0, -1] : List ℤ)).foldl max 0 -
      (cumulativePath ([0, -1] : List ℤ)).foldl min 0
  decide

/-- The valid singleton degree sequence has no positive entry, contradicting
the source's unguarded compressed-sequence assertion `1 ≤ m`. -/
theorem source_compressed_positive_count_fails :
    (∑ v : Fin 1, LabeledTree.singleton.degree v) + 1 = 1 ∧
      ¬ 1 ≤ (Finset.univ.filter
        (fun v : Fin 1 => 0 < LabeledTree.singleton.degree v)).card := by
  exact ⟨LabeledTree.singleton.sum_degree_add_one, by simp⟩

end CriticalTrees
