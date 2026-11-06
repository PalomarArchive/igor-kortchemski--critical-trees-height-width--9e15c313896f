module

public import CriticalTrees.Tree.FoataFuchs.EncodeSourceFresh

/-! # One exact source-path step of the reverse encoder induction -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem encoder_source_step (T : LabeledTree n) (w : WordSpace T.degree)
    (hn : 2 ≤ n) (hroot : T.root = w.val ⟨0, by omega⟩)
    (i : Fin (Compression.zeroLabels T.degree).length) (a b : ℕ)
    (hab : a < b) (hbn : b ≤ n - 1)
    (hanchor : a = 0 ∨ IsRepeat w.val ⟨a, by omega⟩)
    (hnew : ∀ j : Fin (n - 1), a < j.val → j.val < b → ¬ IsRepeat w.val j)
    (hseen : encoderSeenBefore T i.val = sourceSeenBefore T T.degree w.val i.val a)
    (hword : encoderWordPrefix T i.val = (List.ofFn w.val).take a)
    (hedges : ∀ u v,
      (u, v) ∈ ((((List.ofFn w.val).drop a).take (b - a)) ++
        [(Compression.zeroLabels T.degree)[i.val]]).zip
          ((((List.ofFn w.val).drop a).take (b - a)) ++
            [(Compression.zeroLabels T.degree)[i.val]]).tail →
      v ≠ T.root ∧ T.parent v = u) :
    encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val] =
        ((List.ofFn w.val).drop a).take (b - a) ∧
      encoderSeenBefore T (i.val + 1) = sourceSeenBefore T T.degree w.val (i.val + 1) b ∧
      encoderWordPrefix T (i.val + 1) = (List.ofFn w.val).take b := by
  let leaf := (Compression.zeroLabels T.degree)[i.val]
  let seg := ((List.ofFn w.val).drop a).take (b - a)
  let anchor : Fin n := w.val ⟨a, by omega⟩
  obtain ⟨Q, hP, ha, hQ⟩ := sourceSlice_fresh_path T T.degree w hn hroot i a b hab hbn hanchor hnew
  change seg ++ [leaf] = anchor :: Q at hP
  have haseen : anchor ∈ encoderSeenBefore T i.val := by rw [hseen]; exact ha
  have hQfresh : ∀ u ∈ Q, u ∉ encoderSeenBefore T i.val := by
    intro u hu
    rw [hseen]
    exact hQ u hu
  have hlast : (anchor :: Q).getLast? = some leaf := by
    rw [← hP]
    exact List.getLast?_concat
  have hp_edges : ∀ u v, (u, v) ∈ (anchor :: Q).zip (anchor :: Q).tail →
      v ≠ T.root ∧ T.parent v = u := by
    rw [← hP]
    exact hedges
  have hsuffix := fresh_suffix_of_downward_path T (encoderSeenBefore T i.val)
    (parent_mem_encoderSeenBefore T i.val) anchor leaf Q haseen hQfresh hlast hp_edges
  have hsegment : encodeSegment T i.val leaf = seg := by
    apply List.append_cancel_right (bs := [leaf])
    change ((rootPath T leaf).filter (fun u => decide (u ∉ encoderSeenBefore T i.val))).map T.parent ++
      [leaf] = seg ++ [leaf]
    rw [hsuffix.1, hsuffix.2, hP]
  have hunion := seen_union_rootPath_eq_path T (encoderSeenBefore T i.val)
    (parent_mem_encoderSeenBefore T i.val) anchor leaf Q haseen hQfresh hlast hp_edges
  refine ⟨hsegment, ?_, ?_⟩
  · rw [encoderSeenBefore_succ T i.val i.isLt, hunion, ← hP, hseen]
    exact (sourceSeenBefore_update T T.degree w.val i.val a b (by omega) i.isLt).symm
  · rw [encoderWordPrefix_succ T i.val i.isLt, hword, hsegment]
    have hsum : a + (b - a) = b := by omega
    conv_rhs => rw [← hsum, List.take_add]

end CriticalTrees.FoataFuchs
