module

public import CriticalTrees.Tree.FoataFuchs.EncodeSourceAssembly
public import CriticalTrees.Tree.FoataFuchs.EncodeSourceEdgeBridge
public import CriticalTrees.Law.Labeling
public import CriticalTrees.Probability.UniformTransport

/-! # Both concrete source inverses and the actual uniform-word transport -/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- Every genuinely decoded word is the concrete source encoder word. -/
theorem encodes_of_decodes {d : Fin n → ℕ} (T : Compression.DegreeFiber d)
    (w : WordSpace d) (hT : Decodes w T.val) : Encodes T w := by
  rcases T with ⟨T, hdegree⟩
  cases hdegree
  change List.ofFn w.val = encodeList T
  by_cases hn : n = 1
  · subst n
    apply List.ext_getElem (by simp only [List.length_ofFn, length_encodeList])
    intro i hi _
    simp only [List.length_ofFn] at hi
    omega
  · have hn2 : 2 ≤ n := by have := T.size_pos; omega
    apply encodeList_eq_of_source_edges T w hn2 (hT.2.1 hn2)
    intro i a b ha hb u v huv
    have hlen := pathCuts_length_eq_zeroLabels_add_one T.degree T.sum_degree_add_one w
    have hi : i.val + 1 < (pathCuts w.val).length := by
      rw [hlen]
      have := i.isLt
      omega
    obtain ⟨a', b', ha', hb', hab'⟩ := pathCuts_adjacent w.val hn2 i.val hi
    have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
    have hbb : b' = b := Option.some.inj (hb'.symm.trans hb)
    subst a'
    subst b'
    exact source_slice_edges_decodes T.degree w hn2 T hT i.val a b
      (Compression.zeroLabels T.degree)[i.val] hi ha hb (List.getElem?_eq_getElem i.isLt)
      hab' u v huv

/-- The opposite source inverse, with no extra path or counting premise. -/
theorem encode_decode (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d) :
    Encodes (decode d hd w) w :=
  encodes_of_decodes (decode d hd w) w (decode_decodes d hd w)

theorem encode_decode_eq (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d) :
    encode (decode d hd w) = w :=
  (encodes_unique (decode d hd w) w (encode_decode d hd w)).symm

/-- The actual source decoder and encoder, packaged only after both inverses. -/
noncomputable def wordTreeEquiv (d : Fin n → ℕ) (hd : ValidDegree d) :
    WordSpace d ≃ Compression.DegreeFiber d where
  toFun := decode d hd
  invFun := encode
  left_inv := encode_decode_eq d hd
  right_inv := decode_encode hd

@[simp] theorem wordTreeEquiv_apply (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d) :
    wordTreeEquiv d hd w = decode d hd w := rfl

theorem wordTreeEquiv_symm_encodes (d : Fin n → ℕ) (hd : ValidDegree d)
    (T : Compression.DegreeFiber d) : Encodes T ((wordTreeEquiv d hd).symm T) :=
  encode_encodes T

theorem exists_wordTreeEquiv (d : Fin n → ℕ) (hd : ValidDegree d) :
    ∃ e : WordSpace d ≃ Compression.DegreeFiber d,
      (∀ w, e w = decode d hd w) ∧ (∀ T, Encodes T (e.symm T)) :=
  ⟨wordTreeEquiv d hd, fun _ => rfl, wordTreeEquiv_symm_encodes d hd⟩

/-- The image consists of the exact actual degree fibre, with every label retained. -/
theorem image_univ_decode (d : Fin n → ℕ) (hd : ValidDegree d) :
    (Finset.univ : Finset (WordSpace d)).image (fun w => (decode d hd w).val) =
      Law.degreeFinset d := by
  classical
  ext T
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Law.degreeFinset, Finset.mem_filter]
  constructor
  · rintro ⟨w, rfl⟩
    exact (decode d hd w).property
  · intro hdegree
    obtain ⟨w, hw⟩ := (wordTreeEquiv d hd).surjective ⟨T, hdegree⟩
    exact ⟨w, congrArg Subtype.val hw⟩

/-- Uniform words with any valid degree vector map to its genuine uniform tree fibre. -/
theorem map_uniformWord_decode_general (d : Fin n → ℕ) (hd : ValidDegree d) :
    Measure.map (fun w : WordSpace d => (decode d hd w).val)
      (Measure.uniformOfFinset (Finset.univ : Finset (WordSpace d))) =
        Measure.uniformOfFinset (Law.degreeFinset d) := by
  classical
  have hinj : Function.Injective (fun w : WordSpace d => (decode d hd w).val) := by
    intro w v h
    apply (wordTreeEquiv d hd).injective
    exact Subtype.ext h
  rw [Probability.map_uniformOfFinset_image (Finset.univ : Finset (WordSpace d))
    (fun w : WordSpace d => (decode d hd w).val) measurable_from_top hinj.injOn,
    image_univ_decode d hd]

/-- The source compressed specialization of the same actual uniform transport. -/
theorem map_uniformWord_decode (d : Fin n → ℕ) (hd : ValidDegree d) (_hc : IsCompressed d) :
    Measure.map (fun w : WordSpace d => (decode d hd w).val)
      (Measure.uniformOfFinset (Finset.univ : Finset (WordSpace d))) =
        Measure.uniformOfFinset (Law.degreeFinset d) :=
  map_uniformWord_decode_general d hd

end CriticalTrees.FoataFuchs
