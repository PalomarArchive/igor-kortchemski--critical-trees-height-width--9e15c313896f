module

public import CriticalTrees.Tree.FoataFuchs.SourceTerminalEdge
public import CriticalTrees.Tree.FoataFuchs.EncodeSourceBounds

/-! # All consecutive source-path pairs are genuine decoder edges -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem word_slice_pair_cases (w : Fin (n - 1) → Fin n) (a b : ℕ)
    (leaf u v : Fin n) (hab : a < b) (hbn : b ≤ n - 1)
    (hpair : (u, v) ∈ ((((List.ofFn w).drop a).take (b - a)) ++ [leaf]).zip
      ((((List.ofFn w).drop a).take (b - a)) ++ [leaf]).tail) :
    (∃ k l : Fin (n - 1), a ≤ k.val ∧ l.val = k.val + 1 ∧ l.val < b ∧
      u = w k ∧ v = w l) ∨
    (∃ k : Fin (n - 1), a ≤ k.val ∧ k.val + 1 = b ∧ u = w k ∧ v = leaf) := by
  let seg := ((List.ofFn w).drop a).take (b - a)
  have hlen : seg.length = b - a := by
    simp only [seg, List.length_take, List.length_drop, List.length_ofFn]
    omega
  obtain ⟨r, hr, hru, hrv⟩ := mem_zip_tail_iff_getElem.mp hpair
  have hrseg : r < seg.length := by
    change r + 1 < (seg ++ [leaf]).length at hr
    simp only [List.length_append, List.length_singleton] at hr
    omega
  let k : Fin (n - 1) := ⟨a + r, by rw [hlen] at hrseg; omega⟩
  have hku : w k = u := by
    rw [List.getElem_append_left hrseg, List.getElem_take, List.getElem_drop,
      List.getElem_ofFn] at hru
    exact hru
  by_cases hnext : r + 1 < seg.length
  · left
    let l : Fin (n - 1) := ⟨a + (r + 1), by rw [hlen] at hnext; omega⟩
    have hlv : w l = v := by
      rw [List.getElem_append_left hnext, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn] at hrv
      exact hrv
    refine ⟨k, l, by dsimp [k]; omega, by dsimp [k, l]; omega,
      by dsimp [l]; rw [hlen] at hnext; omega, hku.symm, hlv.symm⟩
  · right
    have hlast : r + 1 = seg.length := by omega
    have hleafv : leaf = v := by
      have hright : seg.length ≤ r + 1 := by omega
      rw [List.getElem_append_right hright] at hrv
      have hzero : r + 1 - seg.length = 0 := by omega
      change [leaf][r + 1 - seg.length]'(by simp only [List.length_singleton]; omega) = v at hrv
      simpa only [hzero, List.getElem_cons_zero] using hrv
    refine ⟨k, by dsimp [k]; omega, ?_, hku.symm, hleafv.symm⟩
    dsimp [k]
    rw [hlen] at hlast
    omega

theorem source_slice_edges_decodes (d : Fin n → ℕ) (w : WordSpace d)
    (hn : 2 ≤ n) (T : LabeledTree n) (hT : Decodes w T)
    (i a b : ℕ) (leaf : Fin n)
    (hi : i + 1 < (pathCuts w.val).length)
    (hstart : (pathCuts w.val)[i]? = some a)
    (hend : (pathCuts w.val)[i + 1]? = some b)
    (hleaf : (Compression.zeroLabels d)[i]? = some leaf)
    (hab : a < b) (u v : Fin n)
    (hpair : (u, v) ∈ ((((List.ofFn w.val).drop a).take (b - a)) ++ [leaf]).zip
      ((((List.ofFn w.val).drop a).take (b - a)) ++ [leaf]).tail) :
    v ≠ T.root ∧ T.parent v = u := by
  have hbn := pathCuts_value_le_terminal w.val (i + 1) b hend
  rcases word_slice_pair_cases w.val a b leaf u v hab hbn hpair with
      ⟨k, l, hak, hkl, hlb, hu, hv⟩ | ⟨k, hak, hkb, hu, hv⟩
  · rw [hu, hv]
    exact (sourcePath_internal_edge_decodes d w hn T hT i a b leaf hi hstart hend hleaf
      k l hkl hak hlb).2.2.2.2
  · rw [hu, hv]
    exact (sourcePath_terminal_edge_decodes d w hn T hT i a b leaf hi hstart hend hleaf
      k hak hkb.symm).2

end CriticalTrees.FoataFuchs
