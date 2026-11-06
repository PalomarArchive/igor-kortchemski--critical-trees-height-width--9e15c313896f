module

public import CriticalTrees.Tree.ParentSegments
public import CriticalTrees.Tree.FoataFuchs.EncodeBijection

/-! # Counting tall trees through simple parent segments

Each tall tree supplies a root, a segment start, and a parent word with a long
marked-label-avoiding segment. The first two choices account for the factor
`n²`; the Foata--Fuchs bijection is used only to count the actual tree fibre.
-/

@[expose] public section

namespace CriticalTrees.ParentAssignment

theorem card_tall_decoded_words_le {n L : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ)
    (hd : FoataFuchs.ValidDegree d) (a : Fin n) (hL : L ≤ n - 1) :
    (Finset.univ.filter (fun w : FoataFuchs.WordSpace d =>
      2 * L + 1 < (FoataFuchs.decode d hd w).val.height)).card ≤
      n ^ 2 * (Finset.univ.filter (fun w : FoataFuchs.WordSpace d =>
        ∀ i : Fin L, w.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hL⟩ ≠ a)).card := by
  classical
  let Bad : Finset (FoataFuchs.WordSpace d) := Finset.univ.filter fun w =>
    2 * L + 1 < (FoataFuchs.decode d hd w).val.height
  let Target := Σ r : Fin n, Σ v : Fin n, ↥(avoidingWords d r a v L)
  let T (w : Bad) := FoataFuchs.decode d hd w.val
  have hlong (w : Bad) : 2 * L + 1 < (T w).val.height := (Finset.mem_filter.mp w.property).2
  let start (w : Bad) : Fin n := Classical.choose (tree_has_avoiding_segment (T w).val a L (hlong w))
  have hsegment (w : Bad) : (ofTree (T w).val).HasAvoidingSegment a (start w) L :=
    Classical.choose_spec (tree_has_avoiding_segment (T w).val a L (hlong w))
  let P (w : Bad) : DegreeSpace d := ⟨ofTree (T w).val, (T w).property⟩
  let F : Bad → Target := fun w => ⟨(T w).val.root, start w,
    ⟨degreeWord (P w), by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change HasAvoidingSegment
        (ofRootFunction (ofTree (T w).val).root (ofTree (T w).val).parentWord) a (start w) L
      rw [ofRootFunction_parentWord]
      exact hsegment w⟩⟩
  have hF : Function.Injective F := by
    intro w v h
    have hp := congrArg (fun q : Target => (q.1, q.2.2.val)) h
    change degreeSpaceEquivRootWord d (P w) = degreeSpaceEquivRootWord d (P v) at hp
    have hP := (degreeSpaceEquivRootWord d).injective hp
    have hroot := congrArg (fun Q : DegreeSpace d => Q.val.root) hP
    have hparent := congrArg (fun Q : DegreeSpace d => Q.val.parent) hP
    have htree : (T w).val = (T v).val := LabeledTree.ext hroot hparent
    apply Subtype.ext
    apply (FoataFuchs.wordTreeEquiv d hd).injective
    exact Subtype.ext htree
  have hcard : Bad.card ≤ Fintype.card Target := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF
  let B := (Finset.univ.filter (fun w : FoataFuchs.WordSpace d =>
    ∀ i : Fin L, w.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hL⟩ ≠ a)).card
  have hbound : Fintype.card Target ≤ n ^ 2 * B := by
    calc
      _ = ∑ r : Fin n, ∑ v : Fin n, (avoidingWords d r a v L).card := by
        simp only [Target, Fintype.card_sigma, Fintype.card_coe]
      _ ≤ ∑ _r : Fin n, ∑ _v : Fin n, B := by
        apply Finset.sum_le_sum
        intro r _
        apply Finset.sum_le_sum
        intro v _
        exact card_avoidingWords_le_prefix hn d r a v hL
      _ = n ^ 2 * B := by simp [pow_two, Nat.mul_assoc]
  exact hcard.trans hbound

end CriticalTrees.ParentAssignment
