module

public import CriticalTrees.Tree.FoataFuchs.EncodeCounts
public import CriticalTrees.Tree.FoataFuchs.DecodeProperties

/-! # The concrete source encoder satisfies the actual decoder edge rule -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem encoderSegment_shift (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length) :
    ∃ a : Fin n, encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val] ++
      [(Compression.zeroLabels T.degree)[i.val]] = a :: freshVertices T i := by
  obtain ⟨a, Q, _, _, _, _, hfilter, hparents⟩ :=
    rootPath_fresh_suffix T (encoderSeenBefore T i.val)
      (root_mem_encoderSeenBefore T i.val) (parent_mem_encoderSeenBefore T i.val)
      (Compression.zeroLabels T.degree)[i.val]
  have hQeq : freshVertices T i = Q := hfilter
  refine ⟨a, ?_⟩
  change (freshVertices T i).map T.parent ++ [(Compression.zeroLabels T.degree)[i.val]] =
    a :: freshVertices T i
  rw [hQeq]
  exact hparents

theorem encoderSegment_length (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length) :
    (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length =
      (freshVertices T i).length := by
  change ((freshVertices T i).map T.parent).length = _
  exact List.length_map T.parent

noncomputable def segmentChild (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) : Fin n :=
  (freshVertices T i)[r.val]'(by rw [← encoderSegment_length]; exact r.isLt)

theorem segmentChild_parent (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    T.parent (segmentChild T i r) = encodeFunction T (segmentWordIndex T i r) := by
  rw [encodeFunction_segmentWordIndex]
  have hr : r.val < (freshVertices T i).length := by
    rw [← encoderSegment_length]
    exact r.isLt
  change T.parent ((freshVertices T i)[r.val]'hr) =
    ((freshVertices T i).map T.parent)[r.val]'(by rw [List.length_map]; exact hr)
  rw [List.getElem_map]

theorem segmentChild_ne_root (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    segmentChild T i r ≠ T.root := by
  have hmem : segmentChild T i r ∈ freshVertices T i := List.getElem_mem _
  intro heq
  exact ((mem_freshVertices T i _).mp hmem).2 (heq.symm ▸ root_mem_encoderSeenBefore T i.val)

theorem segmentChild_eq_next_letter (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length)
    (hnext : r.val + 1 < (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    segmentChild T i r =
      (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val])[r.val + 1] := by
  obtain ⟨a, hshift⟩ := encoderSegment_shift T i
  have hr : r.val < (freshVertices T i).length := by rw [← encoderSegment_length]; exact r.isLt
  have hget := congrArg (fun l : List (Fin n) => l[r.val + 1]?) hshift
  rw [List.getElem?_append_left hnext, List.getElem?_cons_succ,
    List.getElem?_eq_getElem hnext, List.getElem?_eq_getElem hr] at hget
  exact (Option.some.inj hget).symm

theorem segmentChild_eq_terminal_leaf (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length)
    (hlast : r.val + 1 = (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    segmentChild T i r = (Compression.zeroLabels T.degree)[i.val] := by
  obtain ⟨a, hshift⟩ := encoderSegment_shift T i
  have hr : r.val < (freshVertices T i).length := by rw [← encoderSegment_length]; exact r.isLt
  have hget := congrArg (fun l : List (Fin n) => l[r.val + 1]?) hshift
  have hleft : (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val] ++
      [(Compression.zeroLabels T.degree)[i.val]])[r.val + 1]? =
      some (Compression.zeroLabels T.degree)[i.val] := by
    rw [List.getElem?_append_right (by omega)]
    have hzero : r.val + 1 -
        (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length = 0 := by omega
    simp only [hzero, List.getElem?_cons_zero]
  rw [hleft, List.getElem?_cons_succ, List.getElem?_eq_getElem hr] at hget
  exact (Option.some.inj hget).symm

end CriticalTrees.FoataFuchs
