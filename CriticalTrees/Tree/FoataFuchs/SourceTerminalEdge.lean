module

public import CriticalTrees.Tree.FoataFuchs.DecodeProperties
public import CriticalTrees.Tree.FoataFuchs.SourcePathEdges

/-! # Terminal leaf edges of explicit Foata--Fuchs source paths -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- If a source path ends at the next cut, its final word entry is attached to
the indexed zero-degree leaf. The resulting last path pair is a genuine parent
edge in every decoded tree. -/
theorem sourcePath_terminal_edge_decodes (d : Fin n → ℕ) (w : WordSpace d)
    (hn : 2 ≤ n) (T : LabeledTree n) (hT : Decodes w T)
    (i a b : ℕ) (leaf : Fin n)
    (hi : i + 1 < (pathCuts w.val).length)
    (hstart : (pathCuts w.val)[i]? = some a)
    (hend : (pathCuts w.val)[i + 1]? = some b)
    (hleaf : (Compression.zeroLabels d)[i]? = some leaf)
    (k : Fin (n - 1)) (hak : a ≤ k.val) (hcut : b = k.val + 1) :
    (w.val k, leaf) ∈
        ((((List.ofFn w.val).drop a).take (b - a) ++ [leaf]).zip
          (((List.ofFn w.val).drop a).take (b - a) ++ [leaf]).tail) ∧
      leaf ≠ T.root ∧ T.parent leaf = w.val k := by
  let seg := ((List.ofFn w.val).drop a).take (b - a)
  let P := seg ++ [leaf]
  have hb : k.val < b := by omega
  have hseglen : seg.length = b - a := by
    dsimp [seg]
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    rw [Nat.min_eq_left]
    omega
  have hnextIndex : k.val - a + 1 < P.length := by
    simp [P, hseglen]
    omega
  have hP : sourcePath? d w.val i = some P := by
    simp [sourcePath?, hstart, hend, hleaf, P, seg]
  have hwordK := sourcePath_word_position d w.val i a b leaf
    hstart hend hleaf k hak hb
  rw [hP] at hwordK
  have hlookupK : P[k.val - a]? = some (w.val k) := by
    simpa [Option.bind_some] using hwordK
  have hlookupLeaf : P[b - a]? = some leaf := by
    change (seg ++ [leaf])[b - a]? = some leaf
    rw [List.getElem?_append_right (by rw [hseglen])]
    have hsub : b - a - seg.length = 0 := by omega
    rw [hsub]
    simp
  have hindex : k.val - a + 1 = b - a := by omega
  rw [← hindex] at hlookupLeaf
  have hgetK : P[k.val - a]'(by omega) = w.val k := by
    have hget := List.getElem?_eq_getElem (l := P) (i := k.val - a) (by omega)
    rw [hlookupK] at hget
    exact (Option.some.inj hget).symm
  have hgetLeaf : P[k.val - a + 1]'(by omega) = leaf := by
    have hget := List.getElem?_eq_getElem (l := P) (i := k.val - a + 1) (by omega)
    rw [hlookupLeaf] at hget
    exact (Option.some.inj hget).symm
  have hpair : (w.val k, leaf) ∈ P.zip P.tail :=
    (mem_zip_tail_iff_getElem).2 ⟨k.val - a, hnextIndex, hgetK, hgetLeaf⟩
  have hbmem : b ∈ pathCuts w.val := by
    obtain ⟨_hidx, hval⟩ := List.getElem?_eq_some_iff.mp hend
    rw [← hval]
    exact List.getElem_mem _
  have hnotNext : ¬ NextIsNew w.val k := by
    cases hnext : nextPosition? k with
    | none => simp [NextIsNew, hnext]
    | some j =>
        have hjval : j.val = k.val + 1 := by
          unfold nextPosition? at hnext
          split_ifs at hnext with h
          · exact congrArg Fin.val (Option.some.inj hnext.symm)
        have hjb : j.val = b := by rw [hcut, hjval]
        have hbword : b < n - 1 := by omega
        have hrepeat : b ∈ repeatPositions w.val := by
          have hbpos : 0 < b := by omega
          rw [pathCuts_eq_repeatPositions] at hbmem
          simp only [List.mem_append, List.mem_singleton] at hbmem
          rcases hbmem with (hbzero | hrep) | hbterminal
          · omega
          · exact hrep
          · omega
        obtain ⟨r, hr, hrval⟩ := (mem_repeatPositions w.val b).mp hrepeat
        have hrj : r = j := Fin.ext (by rw [hrval, hjb])
        have hrepj : IsRepeat w.val j := hrj ▸ hr
        simp [NextIsNew, hnext, hrepj]
  have hrank : repeatsThrough w.val k = i :=
    repeatsThrough_eq_cut_index w.val hn i a b hi hstart hend k hak hb
  have htarget : stepTarget d w.val k = some leaf := by
    rw [stepTarget_eq_nextLeaf?_of_cut d w.val k hnotNext, nextLeaf?, hrank, hleaf]
  have hparent := hT.2.2 k leaf htarget
  exact ⟨by simpa [P, seg] using hpair, hparent⟩

end CriticalTrees.FoataFuchs
