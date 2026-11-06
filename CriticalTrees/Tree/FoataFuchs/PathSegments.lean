module

public import CriticalTrees.Tree.FoataFuchs.PathCuts

/-! # A word position's adjacent Foata--Fuchs path cuts -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- At a word position `k`, the cut list separates into the repeat cuts at or
before `k` and the repeat cuts after `k`. The prefix length is exactly
`repeatsThrough`, so this is the path index used by the decoder's leaf rule. -/
theorem pathCuts_split_at_position (w : Fin (n - 1) → Fin n)
    (k : Fin (n - 1)) :
    pathCuts w =
      [0] ++ (repeatPositions w).filter (· ≤ k.val) ++
        (repeatPositions w).filter (k.val < ·) ++ [n - 1] := by
  rw [pathCuts_eq_repeatPositions]
  conv_lhs => rw [← repeatPositions_split_at w k]
  simp only [List.append_assoc]

/-- The boundary index separating those two repeat lists is the inclusive
repeat count used by `nextLeaf?`. -/
theorem pathCuts_split_rank (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) :
    ((repeatPositions w).filter (· ≤ k.val)).length = repeatsThrough w k := by
  exact (repeatsThrough_eq_repeatPositions_filter_length w k).symm

end CriticalTrees.FoataFuchs

