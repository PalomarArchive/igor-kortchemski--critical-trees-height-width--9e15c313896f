module

public import CriticalTrees.Tree.FoataFuchs.EncodePositions

/-! # The inclusive repeat counter is exactly the source segment index -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem encoderSegment_length_pos (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length) :
    0 < (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length := by
  simp only [encodeSegment, List.length_map]
  change 0 < (freshVertices T i).length
  exact List.length_pos_iff.mpr (freshVertices_ne_nil T hn i)

noncomputable def segmentStart (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length) : Fin (n - 1) :=
  segmentWordIndex T i ⟨0, encoderSegment_length_pos T hn i⟩

theorem segmentStart_injective (T : LabeledTree n) (hn : 2 ≤ n) :
    Function.Injective (segmentStart T hn) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hji
  · have hlt := segmentWordIndex_lt_of_lt T i j hij
      ⟨0, encoderSegment_length_pos T hn i⟩ ⟨0, encoderSegment_length_pos T hn j⟩
    exact False.elim (ne_of_lt hlt h)
  · exact hij
  · have hlt := segmentWordIndex_lt_of_lt T j i hji
      ⟨0, encoderSegment_length_pos T hn j⟩ ⟨0, encoderSegment_length_pos T hn i⟩
    exact False.elim (ne_of_lt hlt h.symm)

theorem segmentStart_le_iff (T : LabeledTree n) (hn : 2 ≤ n)
    (i j : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    segmentStart T hn j ≤ segmentWordIndex T i r ↔ j ≤ i := by
  constructor
  · intro hle
    by_contra h
    have hij : i < j := lt_of_not_ge h
    have hlt := segmentWordIndex_lt_of_lt T i j hij r
      ⟨0, encoderSegment_length_pos T hn j⟩
    exact (not_lt_of_ge hle) hlt
  · intro hji
    rcases lt_or_eq_of_le hji with hji | heq
    · exact le_of_lt (segmentWordIndex_lt_of_lt T j i hji
        ⟨0, encoderSegment_length_pos T hn j⟩ r)
    · subst j
      change (encoderWordPrefix T i.val).length + 0 ≤
        (encoderWordPrefix T i.val).length + r.val
      omega

noncomputable def segmentRepeatPrefixEquiv (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    Fin i.val ≃ {k : Fin (n - 1) // k.val ≤ (segmentWordIndex T i r).val ∧
      IsRepeat (encodeFunction T) k} := by
  let jof : Fin i.val → Fin (Compression.zeroLabels T.degree).length :=
    fun t => ⟨t.val + 1, by have := t.isLt; have := i.isLt; omega⟩
  let f : Fin i.val → {k : Fin (n - 1) // k.val ≤ (segmentWordIndex T i r).val ∧
      IsRepeat (encodeFunction T) k} := fun t =>
    ⟨segmentStart T hn (jof t), by
      constructor
      · apply (segmentStart_le_iff T hn i (jof t) r).mpr
        change t.val + 1 ≤ i.val
        have := t.isLt
        omega
      · exact (encodeFunction_segment_repeat T hn (jof t)
          ⟨0, encoderSegment_length_pos T hn (jof t)⟩).mpr ⟨by dsimp [jof]; omega, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    have hj := segmentStart_injective T hn (congrArg Subtype.val h)
    have hval := congrArg Fin.val hj
    change s.val + 1 = t.val + 1 at hval
    exact Fin.ext (by omega)
  · intro k
    obtain ⟨⟨j, s⟩, hindex⟩ := (encoderPositionEquiv T).surjective k.val
    change segmentWordIndex T j s = k.val at hindex
    have hrep := k.property.2
    rw [← hindex, encodeFunction_segment_repeat T hn j s] at hrep
    have hs : s = ⟨0, encoderSegment_length_pos T hn j⟩ := Fin.ext hrep.2
    subst s
    change segmentStart T hn j = k.val at hindex
    have hle : j ≤ i := (segmentStart_le_iff T hn i j r).mp (by
      rw [hindex]
      exact k.property.1)
    let t : Fin i.val := ⟨j.val - 1, by have := hrep.1; change j.val ≤ i.val at hle; omega⟩
    have hj : jof t = j := by
      apply Fin.ext
      change t.val + 1 = j.val
      dsimp [t]
      omega
    refine ⟨t, Subtype.ext ?_⟩
    change segmentStart T hn (jof t) = k.val
    rw [hj, hindex]

/-- Inclusive counting agrees with the source path/leaf number at every word position. -/
theorem repeatsThrough_segmentWordIndex (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    repeatsThrough (encodeFunction T) (segmentWordIndex T i r) = i.val := by
  rw [repeatsThrough, ← Fintype.card_subtype]
  rw [← Fintype.card_congr (segmentRepeatPrefixEquiv T hn i r), Fintype.card_fin]

end CriticalTrees.FoataFuchs
