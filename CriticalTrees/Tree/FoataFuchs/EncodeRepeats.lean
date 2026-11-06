module

public import CriticalTrees.Tree.FoataFuchs.EncodeDecode
public import Mathlib.Data.List.Infix

/-! # Actual word prefixes and global repeats at encoder segment boundaries -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem isRepeat_iff_mem_take_ofFn (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) :
    IsRepeat w k ↔ w k ∈ (List.ofFn w).take k.val := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, heq⟩
    refine ⟨j.val, ?_, ?_⟩
    · simp only [List.length_ofFn]
      omega
    · simpa only [List.getElem_ofFn] using heq
  · rintro ⟨j, hj, heq⟩
    have hjn : j < n - 1 := by
      simp only [List.length_ofFn] at hj
      omega
    refine ⟨⟨j, hjn⟩, ?_, ?_⟩
    · change j < k.val
      omega
    · simpa only [List.getElem_ofFn] using heq

theorem encoderWordPrefix_isPrefix (T : LabeledTree n) (i : ℕ) :
    encoderWordPrefix T i <+: encodeList T := by
  have h := ((List.take_prefix i (List.ofFn (freshVertices T))).flatten).map T.parent
  change encoderWordPrefix T i <+: (freshEnumeration T).map T.parent at h
  rw [← encodeList_eq_map_freshEnumeration] at h
  exact h

theorem encoderWordPrefix_eq_take (T : LabeledTree n) (i : ℕ) :
    (encodeList T).take (encoderWordPrefix T i).length = encoderWordPrefix T i :=
  (List.prefix_iff_eq_take.mp (encoderWordPrefix_isPrefix T i)).symm

theorem encoderWordPrefix_length_le (T : LabeledTree n) (i : ℕ) :
    (encoderWordPrefix T i).length ≤ n - 1 := by
  have h := (encoderWordPrefix_isPrefix T i).length_le
  rwa [length_encodeList] at h

/-- The actual encoded label at an already explored prefix boundary is a repeat
exactly when its label is a positive explored vertex. -/
theorem encode_repeat_at_boundary {d : Fin n → ℕ} (T : Compression.DegreeFiber d)
    (hn : 2 ≤ n) (i : ℕ) (hi : 0 < i)
    (hib : i ≤ (Compression.zeroLabels T.val.degree).length) (k : Fin (n - 1))
    (hk : k.val = (encoderWordPrefix T.val i).length) :
    IsRepeat (encode T).val k ↔
      (encode T).val k ∈ encoderSeenBefore T.val i := by
  rw [isRepeat_iff_mem_take_ofFn, encode_encodes T, hk,
    encoderWordPrefix_eq_take, encoderWordPrefix_support T.val hn i hi hib]
  have hpositive : T.val.degree ((encode T).val k) ≠ 0 := by
    have h := word_degree_ne_zero d (encode T) k
    simpa only [T.property] using h
  exact and_iff_left hpositive

end CriticalTrees.FoataFuchs
