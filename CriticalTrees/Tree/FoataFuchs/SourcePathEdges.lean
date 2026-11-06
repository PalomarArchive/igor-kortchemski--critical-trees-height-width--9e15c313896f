module

public import CriticalTrees.Tree.FoataFuchs.DecodeConstruction
public import CriticalTrees.Tree.FoataFuchs.SourceCutFacts

/-! # Word edges inside explicit Foata--Fuchs source paths -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

private theorem getElem_value_of_getElem? {α : Type*} {l : List α} {i : ℕ} {x : α}
    (h : l[i]? = some x) (hi : i < l.length) : l[i]'hi = x := by
  have hget : l[i]? = some (l[i]'hi) := List.getElem?_eq_getElem (l := l) (i := i) hi
  rw [h] at hget
  exact Option.some.inj hget.symm

/-- The repeat rank of the last word position before a cut is the index of
that source path in the cut list. -/
theorem repeatsThrough_eq_cut_index (w : Fin (n - 1) → Fin n) (hn : 2 ≤ n)
    (i a b : ℕ) (hi : i + 1 < (pathCuts w).length)
    (ha : (pathCuts w)[i]? = some a) (hb : (pathCuts w)[i + 1]? = some b)
    (k : Fin (n - 1)) (hak : a ≤ k.val) (hkb : k.val < b) :
    repeatsThrough w k = i := by
  let q := repeatsThrough w k
  obtain ⟨c, d, hqc, hqd, hck, hkd⟩ := pathCuts_rank_bracket w k
  have hsorted := pathCuts_sorted w hn
  have hqi : q < (pathCuts w).length := by
    have := (List.getElem?_eq_some_iff.mp hqc).1
    omega
  have hq1 : q + 1 < (pathCuts w).length :=
    (List.getElem?_eq_some_iff.mp hqd).1
  have hii : i < (pathCuts w).length := by omega
  have hi1 : i + 1 < (pathCuts w).length := hi
  have hqval : (pathCuts w)[q]'hqi = c :=
    getElem_value_of_getElem? hqc hqi
  have hq1val : (pathCuts w)[q + 1]'hq1 = d :=
    getElem_value_of_getElem? hqd hq1
  have hival : (pathCuts w)[i]'hii = a := getElem_value_of_getElem? ha hii
  have hi1val : (pathCuts w)[i + 1]'hi1 = b := getElem_value_of_getElem? hb hi1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hqiLt | hiqLt
  · have hq1le : q + 1 ≤ i := by omega
    rcases eq_or_lt_of_le hq1le with hEq | hLt
    · have heq : d = a := by
        have hidxeq : (pathCuts w)[q + 1]'hq1 = (pathCuts w)[i]'hii := by
          simp only [hEq]
        exact hq1val.symm.trans (hidxeq.trans hival)
      omega
    · have hlt : d < a := by
        have := hsorted.getElem_lt_getElem_of_lt (hi := hq1) (hj := hii) hLt
        rw [hq1val, hival] at this
        exact this
      omega
  · have hi1le : i + 1 ≤ q := by omega
    rcases eq_or_lt_of_le hi1le with hEq | hLt
    · have heq : b = c := by
        have hidxeq : (pathCuts w)[i + 1]'hi1 = (pathCuts w)[q]'hqi := by
          simp only [hEq]
        exact hi1val.symm.trans (hidxeq.trans hqval)
      omega
    · have hlt : b < c := by
        have := hsorted.getElem_lt_getElem_of_lt (hi := hi1) (hj := hqi) hLt
        rw [hi1val, hqval] at this
        exact this
      omega

/-- Every explicit cut is at most the terminal boundary. -/
private theorem pathCut_le_terminal (w : Fin (n - 1) → Fin n) {r : ℕ}
    (hr : r ∈ pathCuts w) : r ≤ n - 1 := by
  rw [pathCuts_eq_repeatPositions] at hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with (hr0 | hrep) | hrend
  · omega
  · exact le_of_lt (repeatPositions_mem_bounds w hrep).2
  · omega

/-- Consecutive internal word entries of an explicit source path are the
corresponding genuine attachment edge, hence a parent edge in every decoded
tree. -/
theorem sourcePath_internal_edge_decodes (d : Fin n → ℕ) (w : WordSpace d)
    (hn : 2 ≤ n) (T : LabeledTree n) (hT : Decodes w T)
    (i a b : ℕ) (leaf : Fin n)
    (hi : i + 1 < (pathCuts w.val).length)
    (hstart : (pathCuts w.val)[i]? = some a)
    (hend : (pathCuts w.val)[i + 1]? = some b)
    (hleaf : (Compression.zeroLabels d)[i]? = some leaf)
    (k l : Fin (n - 1)) (hl : l.val = k.val + 1)
    (hak : a ≤ k.val) (hlb : l.val < b) :
    (w.val k, w.val l) ∈
        (((List.ofFn w.val).drop a).take (b - a) ++ [leaf]).zip
          (((List.ofFn w.val).drop a).take (b - a) ++ [leaf]).tail ∧
      l.val ∉ repeatPositions w.val ∧
      l.val ≠ 0 ∧ l.val < n - 1 ∧
      (w.val l ≠ T.root ∧ T.parent (w.val l) = w.val k) := by
  let seg := ((List.ofFn w.val).drop a).take (b - a)
  let P := seg ++ [leaf]
  have hbmem : b ∈ pathCuts w.val := by
    have hval := getElem_value_of_getElem? hend (by omega)
    rw [← hval]
    exact List.getElem_mem _
  have hbnd : b ≤ n - 1 := pathCut_le_terminal w.val hbmem
  have hseglen : seg.length = b - a := by
    dsimp [seg]
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    rw [Nat.min_eq_left]
    omega
  have hj : k.val - a + 1 < b - a := by omega
  have hjP : k.val - a + 1 < P.length := by
    simp [P, hseglen]
    omega
  have hP : sourcePath? d w.val i = some P := by
    simp [sourcePath?, hstart, hend, hleaf, P, seg]
  have hwordK := sourcePath_word_position d w.val i a b leaf
    hstart hend hleaf k hak (by omega)
  have hwordL := sourcePath_word_position d w.val i a b leaf
    hstart hend hleaf l (by omega) hlb
  rw [hP] at hwordK hwordL
  have hlookupK : P[k.val - a]? = some (w.val k) := by
    simpa [Option.bind_some] using hwordK
  have hindex : l.val - a = k.val - a + 1 := by omega
  rw [hindex] at hwordL
  have hlookupL : P[k.val - a + 1]? = some (w.val l) := by
    simpa [Option.bind_some] using hwordL
  have hgetK : P[k.val - a]'(by omega) = w.val k := by
    have hget := List.getElem?_eq_getElem (l := P) (i := k.val - a) (by omega)
    rw [hlookupK] at hget
    exact (Option.some.inj hget).symm
  have hgetL : P[k.val - a + 1]'(by omega) = w.val l := by
    have hget := List.getElem?_eq_getElem (l := P) (i := k.val - a + 1) (by omega)
    rw [hlookupL] at hget
    exact (Option.some.inj hget).symm
  have hpair : (w.val k, w.val l) ∈ P.zip P.tail :=
    (mem_zip_tail_iff_getElem).2 ⟨k.val - a, hjP, hgetK, hgetL⟩
  have hnotrep : ¬ IsRepeat w.val l := by
    intro hrep
    have hmem : l.val ∈ repeatPositions w.val :=
      (mem_repeatPositions w.val _).mpr ⟨l, hrep, rfl⟩
    exact no_repeat_between_pathCuts w.val hn i hi a b hstart hend
      (by omega) hlb hmem
  have hnotmem : l.val ∉ repeatPositions w.val := by
    intro hmem
    obtain ⟨j, hjrep, hjval⟩ := (mem_repeatPositions w.val l.val).mp hmem
    have hjeq : j = l := Fin.ext hjval
    exact hnotrep (hjeq ▸ hjrep)
  have htarget := stepTarget_of_next_first d w.val k l hl hnotrep
  have hparent := hT.2.2 k (w.val l) htarget
  have hlbounds : l.val < n - 1 := l.isLt
  exact ⟨hpair, hnotmem, by omega, hlbounds, hparent⟩

end CriticalTrees.FoataFuchs
