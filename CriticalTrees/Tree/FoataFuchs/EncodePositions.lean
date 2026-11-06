module

public import CriticalTrees.Tree.FoataFuchs.EncodeRecovery
public import Mathlib.Algebra.BigOperators.Fin

/-! # Every actual word position has its unique segment and local index -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem encoderWordPrefix_mono (T : LabeledTree n) {i j : ℕ} (hij : i ≤ j) :
    encoderWordPrefix T i <+: encoderWordPrefix T j := by
  have h := ((List.take_prefix_take_left (l := List.ofFn (freshVertices T)) hij).flatten).map T.parent
  exact h

theorem segmentWordIndex_lt_of_lt (T : LabeledTree n)
    (i j : Fin (Compression.zeroLabels T.degree).length) (hij : i < j)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length)
    (s : Fin (encodeSegment T j.val (Compression.zeroLabels T.degree)[j.val]).length) :
    segmentWordIndex T i r < segmentWordIndex T j s := by
  have hmono := (encoderWordPrefix_mono T (i := i.val + 1) (j := j.val) (by omega)).length_le
  rw [encoderWordPrefix_succ T i.val i.isLt, List.length_append] at hmono
  change (encoderWordPrefix T i.val).length + r.val < (encoderWordPrefix T j.val).length + s.val
  have := r.isLt
  omega

/-- Position pairs for the actual source encoder, with the real segment lengths. -/
abbrev EncoderPosition (T : LabeledTree n) :=
  Σ i : Fin (Compression.zeroLabels T.degree).length,
    Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length

theorem segmentWordIndex_sigma_injective (T : LabeledTree n) :
    Function.Injective (fun p : EncoderPosition T => segmentWordIndex T p.1 p.2) := by
  rintro ⟨i, r⟩ ⟨j, s⟩ h
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · have := segmentWordIndex_lt_of_lt T i j hij r s
      exact False.elim (ne_of_lt this h)
    · exact hij
    · have := segmentWordIndex_lt_of_lt T j i hji s r
      exact False.elim (ne_of_lt this h.symm)
  subst j
  have hrs : r = s := by
    apply Fin.ext
    have hval := congrArg Fin.val h
    change (encoderWordPrefix T i.val).length + r.val =
      (encoderWordPrefix T i.val).length + s.val at hval
    omega
  subst s
  rfl

theorem card_encoderPosition (T : LabeledTree n) :
    Fintype.card (EncoderPosition T) = n - 1 := by
  simp only [EncoderPosition, Fintype.card_sigma, Fintype.card_fin]
  simp only [encodeSegment, List.length_map]
  change (∑ i : Fin (Compression.zeroLabels T.degree).length,
    (freshVertices T i).length) = n - 1
  rw [← List.sum_ofFn, List.ofFn_comp' (freshVertices T) List.length,
    ← List.length_flatten]
  exact length_freshEnumeration T

noncomputable def encoderPositionEquiv (T : LabeledTree n) : EncoderPosition T ≃ Fin (n - 1) :=
  Equiv.ofBijective (fun p => segmentWordIndex T p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨segmentWordIndex_sigma_injective T, by rw [card_encoderPosition, Fintype.card_fin]⟩)

@[simp] theorem encoderPositionEquiv_apply (T : LabeledTree n) (p : EncoderPosition T) :
    encoderPositionEquiv T p = segmentWordIndex T p.1 p.2 := rfl

end CriticalTrees.FoataFuchs
