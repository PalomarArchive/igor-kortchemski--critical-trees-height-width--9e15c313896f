module

public import CriticalTrees.Tree.FoataFuchs.EncodeTreeRecovery

/-! # The actual optional decoder target is the child discovered by the encoder -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem nextPosition?_some_val (k j : Fin (n - 1)) (h : nextPosition? k = some j) :
    j.val = k.val + 1 := by
  unfold nextPosition? at h
  split_ifs at h with hk
  exact congrArg Fin.val (Option.some.inj h.symm)

theorem encode_terminal_is_cut (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length)
    (hlast : r.val + 1 = (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    ¬ NextIsNew (encodeFunction T) (segmentWordIndex T i r) := by
  unfold NextIsNew
  cases hnext : nextPosition? (segmentWordIndex T i r) with
  | none => exact not_false
  | some j =>
    have hjval := nextPosition?_some_val _ j hnext
    have hoffset : j.val = (encoderWordPrefix T (i.val + 1)).length := by
      rw [encoderWordPrefix_succ T i.val i.isLt, List.length_append]
      change j.val = (encoderWordPrefix T i.val).length + r.val + 1 at hjval
      omega
    have hinext : i.val + 1 < (Compression.zeroLabels T.degree).length := by
      by_contra h
      have heq : i.val + 1 = (Compression.zeroLabels T.degree).length := by have := i.isLt; omega
      rw [heq, encoderWordPrefix_full, length_encodeList] at hoffset
      have := j.isLt
      omega
    let i' : Fin (Compression.zeroLabels T.degree).length := ⟨i.val + 1, hinext⟩
    have hjstart : j = segmentStart T hn i' := by
      apply Fin.ext
      change j.val = (encoderWordPrefix T (i.val + 1)).length + 0
      omega
    have hrepeat : IsRepeat (encodeFunction T) j := by
      rw [hjstart]
      exact (encodeFunction_segment_repeat T hn i'
        ⟨0, encoderSegment_length_pos T hn i'⟩).mpr ⟨by dsimp [i']; omega, rfl⟩
    exact fun h => h hrepeat

theorem stepTarget_encodeFunction (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    stepTarget T.degree (encodeFunction T) (segmentWordIndex T i r) =
      some (segmentChild T i r) := by
  by_cases hnext : r.val + 1 < (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length
  · let s : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length :=
      ⟨r.val + 1, hnext⟩
    have hsnext : (segmentWordIndex T i s).val = (segmentWordIndex T i r).val + 1 := by
      change (encoderWordPrefix T i.val).length + (r.val + 1) =
        (encoderWordPrefix T i.val).length + r.val + 1
      omega
    have hsfirst : ¬ IsRepeat (encodeFunction T) (segmentWordIndex T i s) := by
      rw [encodeFunction_segment_repeat T hn i s]
      intro h
      have hz := h.2
      change r.val + 1 = 0 at hz
      omega
    have hstep := stepTarget_of_next_first T.degree (encodeFunction T)
      (segmentWordIndex T i r) (segmentWordIndex T i s) hsnext hsfirst
    rw [encodeFunction_segmentWordIndex] at hstep
    have hlabel : (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val])[s.val] =
        segmentChild T i r := (segmentChild_eq_next_letter T i r hnext).symm
    exact hstep.trans (congrArg some hlabel)
  · have hlast : r.val + 1 =
        (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length := by
      have := r.isLt
      omega
    rw [stepTarget_eq_nextLeaf?_of_cut T.degree (encodeFunction T) _
      (encode_terminal_is_cut T hn i r hlast), nextLeaf?,
      repeatsThrough_segmentWordIndex T hn i r, List.getElem?_eq_getElem i.isLt,
      segmentChild_eq_terminal_leaf T i r hlast]

theorem encodeFunction_first (T : LabeledTree n) (hn : 2 ≤ n) :
    encodeFunction T ⟨0, by omega⟩ = T.root := by
  have hpos := (Compression.positiveCount_bounds T.degree T.sum_degree_add_one).2.1
  have hlength := length_zeroLabels T.degree
  have hleafpos : 0 < (Compression.zeroLabels T.degree).length := by omega
  let i : Fin (Compression.zeroLabels T.degree).length := ⟨0, hleafpos⟩
  have hsegpos := encoderSegment_length_pos T hn i
  let r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length :=
    ⟨0, hsegpos⟩
  obtain ⟨a, ha, hhead, _, _, _⟩ := encoderSegment_shape T hn i
  have haroot : a = T.root := by
    change a ∈ encoderSeenBefore T 0 at ha
    simpa only [encoderSeenBefore, List.take_zero, List.flatMap_nil, List.toFinset_nil,
      Finset.union_empty, Finset.mem_singleton] using ha
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hsegpos] at hhead
  have hk : segmentWordIndex T i r = ⟨0, by omega⟩ := by
    apply Fin.ext
    change (encoderWordPrefix T 0).length + 0 = 0
    rw [encoderWordPrefix_zero]
    rfl
  calc
    encodeFunction T ⟨0, by omega⟩ = encodeFunction T (segmentWordIndex T i r) :=
      congrArg (encodeFunction T) hk.symm
    _ = (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val])[r.val] :=
      encodeFunction_segmentWordIndex T i r
    _ = a := Option.some.inj hhead
    _ = T.root := haroot

/-- The concrete encoder satisfies the genuine source decoder relation. -/
theorem encode_decodes {d : Fin n → ℕ} (T : Compression.DegreeFiber d) :
    Decodes (encode T) T.val := by
  by_cases hn : n = 1
  · subst n
    refine ⟨fun _ => Subsingleton.elim _ _, ?_, ?_⟩
    · intro h
      omega
    · intro k
      exact Fin.elim0 k
  · have hn2 : 2 ≤ n := by have := T.val.size_pos; omega
    refine ⟨?_, ?_, ?_⟩
    · intro h
      omega
    · intro _
      exact (encodeFunction_first T.val hn2).symm
    · intro k v hv
      obtain ⟨⟨i, r⟩, hk⟩ := (encoderPositionEquiv T.val).surjective k
      change segmentWordIndex T.val i r = k at hk
      have hactual : stepTarget T.val.degree (encodeFunction T.val) k =
          some (segmentChild T.val i r) := by
        rw [← hk]
        exact stepTarget_encodeFunction T.val hn2 i r
      have hdstep := congrArg
        (fun q : Fin n → ℕ => stepTarget q (encodeFunction T.val) k) T.property.symm
      have hstep : stepTarget d (encode T).val k = some (segmentChild T.val i r) :=
        hdstep.trans hactual
      have heq : segmentChild T.val i r = v := Option.some.inj (hstep.symm.trans hv)
      refine ⟨heq ▸ segmentChild_ne_root T.val i r, ?_⟩
      have hp := segmentChild_parent T.val i r
      rw [hk] at hp
      exact heq ▸ hp

theorem decode_encode {d : Fin n → ℕ} (hd : ValidDegree d)
    (T : Compression.DegreeFiber d) : decode d hd (encode T) = T :=
  (decode_unique d hd (encode T) T (encode_decodes T)).symm

/-- The reviewed inverse target for any word equal to the concrete source list. -/
theorem decode_eq_of_encodes {d : Fin n → ℕ} (hd : ValidDegree d)
    (T : Compression.DegreeFiber d) (w : WordSpace d) (hw : Encodes T w) :
    decode d hd w = T := by
  rw [encodes_unique T w hw]
  exact decode_encode hd T

end CriticalTrees.FoataFuchs
