module

public import CriticalTrees.Tree.FoataFuchs.PathCuts

/-! # Initial and terminal source cuts indexed by the actual zero labels -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem zeroLabels_length_eq_repeatCount_add_one (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) :
    (Compression.zeroLabels d).length = repeatCount w.val + 1 := by
  have hlen := length_zeroLabels d
  have hpos := (Compression.positiveCount_bounds d hd).1
  have hm := (Compression.positiveCount_bounds d hd).2.1
  rw [repeatCount_eq_of_valid d hd w]
  omega

theorem pathCuts_length_eq_zeroLabels_add_one (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) :
    (pathCuts w.val).length = (Compression.zeroLabels d).length + 1 := by
  rw [pathCuts_length, zeroLabels_length_eq_repeatCount_add_one d hd w]

@[simp] theorem pathCuts_initial (w : Fin (n - 1) → Fin n) :
    (pathCuts w)[0]? = some 0 := by
  simp only [pathCuts, List.cons_append, List.getElem?_cons_zero]

theorem pathCuts_terminal (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d) :
    (pathCuts w.val)[(Compression.zeroLabels d).length]? = some (n - 1) := by
  rw [zeroLabels_length_eq_repeatCount_add_one d hd w, pathCuts_eq_repeatPositions]
  have hprefix : ([0] ++ repeatPositions w.val).length ≤ repeatCount w.val + 1 := by
    rw [List.length_append, List.length_singleton, length_repeatPositions]
    omega
  rw [List.getElem?_append_right hprefix]
  simp only [List.length_append, List.length_singleton, length_repeatPositions]
  have hzero : repeatCount w.val + 1 - (1 + repeatCount w.val) = 0 := by omega
  simp only [hzero, List.getElem?_cons_zero]

theorem pathCuts_value_le_terminal (w : Fin (n - 1) → Fin n) (i a : ℕ)
    (ha : (pathCuts w)[i]? = some a) : a ≤ n - 1 := by
  have hmem := List.mem_of_getElem? ha
  rw [pathCuts_eq_repeatPositions] at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (ha0 | hrep) | haterm
  · omega
  · have hbound := repeatPositions_mem_bounds w hrep
    omega
  · omega

end CriticalTrees.FoataFuchs
