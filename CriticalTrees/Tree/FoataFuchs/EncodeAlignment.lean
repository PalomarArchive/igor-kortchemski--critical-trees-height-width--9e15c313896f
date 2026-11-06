module

public import CriticalTrees.Tree.FoataFuchs.EncodeRepeats

/-! # Word positions inside the actual nonempty encoder segments -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem encoderSegment_shape (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length) :
    ∃ a : Fin n,
      a ∈ encoderSeenBefore T i.val ∧
      (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).head? = some a ∧
      (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).Nodup ∧
      (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]) ≠ [] ∧
      ∀ u ∈ (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).tail,
        u ∉ encoderSeenBefore T i.val := by
  let leaf := (Compression.zeroLabels T.degree)[i.val]
  let S := encoderSeenBefore T i.val
  obtain ⟨a, Q, R, hpath, ha, hQ, hfilter, hparents⟩ :=
    rootPath_fresh_suffix T S (root_mem_encoderSeenBefore T i.val)
      (parent_mem_encoderSeenBefore T i.val) leaf
  have hQeq : freshVertices T i = Q := hfilter
  have hseg : encodeSegment T i.val leaf = Q.map T.parent := by
    change (freshVertices T i).map T.parent = Q.map T.parent
    rw [hQeq]
  have hQne : Q ≠ [] := hQeq ▸ freshVertices_ne_nil T hn i
  have hsegne : encodeSegment T i.val leaf ≠ [] := by
    rw [hseg]
    exact fun h => hQne (List.map_eq_nil_iff.mp h)
  have hpathnodup : (a :: Q).Nodup := by
    have h := rootPath_nodup T leaf
    rw [hpath] at h
    exact (List.nodup_append.mp h).2.1
  have hfull : encodeSegment T i.val leaf ++ [leaf] = a :: Q := by rw [hseg]; exact hparents
  have hsegnd : (encodeSegment T i.val leaf).Nodup := by
    rw [← hfull] at hpathnodup
    exact (List.nodup_append.mp hpathnodup).1
  have hhead := congrArg List.head? hfull
  rw [List.head?_append_of_ne_nil _ hsegne] at hhead
  have htail := congrArg List.tail hfull
  rw [List.tail_append_singleton_of_ne_nil hsegne, List.tail_cons] at htail
  refine ⟨a, ha, hhead, hsegnd, hsegne, ?_⟩
  intro u hu
  apply hQ u
  rw [← htail]
  exact List.mem_append_left _ hu

/-- Index a word entry by its actual leaf segment and its position in that segment. -/
noncomputable def segmentWordIndex (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    Fin (n - 1) :=
  ⟨(encoderWordPrefix T i.val).length + r.val, by
    have hlen := encoderWordPrefix_length_le T (i.val + 1)
    rw [encoderWordPrefix_succ T i.val i.isLt, List.length_append] at hlen
    have := r.isLt
    omega⟩

theorem encodeFunction_segmentWordIndex (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    encodeFunction T (segmentWordIndex T i r) =
      (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val])[r.val] := by
  have hp := encoderWordPrefix_isPrefix T (i.val + 1)
  rw [encoderWordPrefix_succ T i.val i.isLt] at hp
  have hbound : (encoderWordPrefix T i.val).length + r.val <
      (encoderWordPrefix T i.val ++ encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length := by
    rw [List.length_append]
    have := r.isLt
    omega
  have hget := hp.getElem hbound
  rw [List.getElem_append_right (by omega)] at hget
  simp only [Nat.add_sub_cancel_left] at hget
  exact hget.symm

theorem encodeList_take_segmentWordIndex (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    (encodeList T).take (segmentWordIndex T i r).val = encoderWordPrefix T i.val ++
      (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).take r.val := by
  have hp := encoderWordPrefix_isPrefix T (i.val + 1)
  rw [encoderWordPrefix_succ T i.val i.isLt] at hp
  obtain ⟨tail, htail⟩ := hp
  have hbound : (segmentWordIndex T i r).val ≤
      (encoderWordPrefix T i.val ++ encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length := by
    rw [List.length_append]
    change _ + r.val ≤ _
    have := r.isLt
    omega
  have hprefixlen : (encoderWordPrefix T i.val).length ≤ (segmentWordIndex T i r).val := by
    change _ ≤ _ + r.val
    omega
  rw [← htail, List.take_append_of_le_length hbound]
  rw [List.take_append, List.take_of_length_le hprefixlen]
  simp only [segmentWordIndex, Nat.add_sub_cancel_left]

end CriticalTrees.FoataFuchs
