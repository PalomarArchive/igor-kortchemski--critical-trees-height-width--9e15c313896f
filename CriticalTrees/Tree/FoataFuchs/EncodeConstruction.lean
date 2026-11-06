module

public import CriticalTrees.Tree.FoataFuchs.EncodeEnumeration
public import CriticalTrees.Tree.FoataFuchs.EncodeSuffix

/-! # The actual source list gives a unique fixed-multiplicity word -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem card_filter_eq_count_ofFn {m : ℕ} (f : Fin m → Fin n) (v : Fin n) :
    (Finset.univ.filter (fun k => f k = v)).card = (List.ofFn f).count v := by
  have hof : List.ofFn f = (List.finRange m).map f := List.ofFn_comp' id f
  rw [hof, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _), List.toFinset_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, List.mem_toFinset,
    List.mem_finRange, Function.comp_apply, beq_iff_eq, true_and]

/-- Read the concrete source list at a genuine word index, using its proved length. -/
noncomputable def encodeFunction (T : LabeledTree n) : Fin (n - 1) → Fin n :=
  fun k => (encodeList T)[k.val]'(by rw [length_encodeList]; exact k.isLt)

theorem ofFn_encodeFunction (T : LabeledTree n) :
    List.ofFn (encodeFunction T) = encodeList T := by
  apply List.ext_getElem (by simp only [List.length_ofFn, length_encodeList])
  intro i hi hi'
  simp only [List.getElem_ofFn, encodeFunction]

/-- The concrete source inverse, with exact occurrence counts proved. -/
noncomputable def encode {d : Fin n → ℕ} (T : Compression.DegreeFiber d) : WordSpace d :=
  ⟨encodeFunction T.val, by
    intro v
    rw [card_filter_eq_count_ofFn, ofFn_encodeFunction, count_encodeList, T.property]⟩

theorem encode_encodes {d : Fin n → ℕ} (T : Compression.DegreeFiber d) :
    Encodes T (encode T) := ofFn_encodeFunction T.val

theorem encodes_unique {d : Fin n → ℕ} (T : Compression.DegreeFiber d)
    (w : WordSpace d) (hw : Encodes T w) : w = encode T := by
  apply Subtype.ext
  apply List.ofFn_injective
  exact hw.trans (encode_encodes T).symm

theorem existsUnique_encodes (d : Fin n → ℕ) (_hd : ValidDegree d)
    (T : Compression.DegreeFiber d) : ∃! w : WordSpace d, Encodes T w :=
  ⟨encode T, encode_encodes T, fun _ hw => encodes_unique T _ hw⟩

end CriticalTrees.FoataFuchs
