module

public import CriticalTrees.Tree.Labeled

/-! # Long root paths contain a segment avoiding any one marked vertex -/

@[expose] public section

namespace CriticalTrees.LabeledTree

theorem exists_parent_segment_avoiding {n : ℕ} (T : LabeledTree n)
    (a : Fin n) (L : ℕ) (hheight : 2 * L + 1 < T.height) :
    ∃ v : Fin n, L ≤ T.depth v ∧ ∀ i : ℕ, i ≤ L → T.parent^[i] v ≠ a := by
  obtain ⟨v, _, hv⟩ := Finset.lt_sup_iff.mp hheight
  have hL : L ≤ T.depth v := by omega
  by_cases ha : T.depth a ≤ L
  · refine ⟨v, hL, ?_⟩
    intro i hi heq
    have hd := congrArg T.depth heq
    rw [T.depth_iterate_parent] at hd
    omega
  · let w := T.parent^[T.depth v - L] v
    have hw : T.depth w = L := by
      rw [T.depth_iterate_parent]
      omega
    refine ⟨w, hw.ge, ?_⟩
    intro i hi heq
    have hd := congrArg T.depth heq
    rw [T.depth_iterate_parent, hw] at hd
    omega

end CriticalTrees.LabeledTree
