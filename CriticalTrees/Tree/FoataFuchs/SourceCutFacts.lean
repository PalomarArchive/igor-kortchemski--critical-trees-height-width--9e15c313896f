module

public import CriticalTrees.Tree.FoataFuchs.SourcePaths

/-! # Structural facts about adjacent Foata--Fuchs cuts -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- Every valid adjacent index in the cut list has two strictly increasing
boundary values. -/
theorem pathCuts_adjacent (w : Fin (n - 1) → Fin n) (hn : 2 ≤ n)
    (i : ℕ) (hi : i + 1 < (pathCuts w).length) :
    ∃ a b, (pathCuts w)[i]? = some a ∧ (pathCuts w)[i + 1]? = some b ∧ a < b := by
  have hi0 : i < (pathCuts w).length := by omega
  let a := (pathCuts w)[i]'hi0
  let b := (pathCuts w)[i + 1]'hi
  refine ⟨a, b, List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi, ?_⟩
  exact (pathCuts_sorted w hn).getElem_lt_getElem_of_lt
    (hi := hi0) (hj := hi) (by omega)

/-- Every cut strictly between the initial and terminal boundary is a global
repeat position. -/
theorem pathCuts_internal_is_repeat (w : Fin (n - 1) → Fin n) (hn : 2 ≤ n)
    (i : ℕ) (hi0 : 0 < i) (hi : i + 1 < (pathCuts w).length) :
    (pathCuts w)[i]'(by omega) ∈ repeatPositions w := by
  let cuts := pathCuts w
  have hicuts : i + 1 < cuts.length := by simpa [cuts] using hi
  let a := cuts[i]'(by omega)
  have hsorted : cuts.SortedLT := by
    simpa [cuts] using pathCuts_sorted w hn
  have hfirstIdx : 0 < cuts.length := by simp [cuts, pathCuts]
  have hfirst : cuts[0]'hfirstIdx = 0 := by
    simp [cuts, pathCuts]
  have hlastIdx : i < cuts.length - 1 := by omega
  have hlastOpt : cuts[cuts.length - 1]? = some (n - 1) := by
    rw [← List.getLast?_eq_getElem?]
    dsimp [cuts]
    rw [pathCuts_eq_repeatPositions, List.getLast?_append]
    simp
  have hlast : cuts[cuts.length - 1]'(by omega) = n - 1 := by
    have hlastIndex : cuts.length - 1 < cuts.length := by omega
    have hget : cuts[cuts.length - 1]? =
        some (cuts[cuts.length - 1]'hlastIndex) :=
      List.getElem?_eq_getElem (l := cuts) (i := cuts.length - 1) hlastIndex
    rw [hlastOpt] at hget
    exact Option.some.inj hget.symm
  have hpos : 0 < a := by
    have := hsorted.getElem_lt_getElem_of_lt (i := 0) (j := i)
      (hi := hfirstIdx) (hj := by omega) hi0
    simpa [a, hfirst] using this
  have hposEnd : a < n - 1 := by
    have := hsorted.getElem_lt_getElem_of_lt (i := i) (j := cuts.length - 1)
      (hi := by omega) (hj := by omega) hlastIdx
    rw [hlast] at this
    exact this
  have hamem : a ∈ cuts := List.getElem_mem _
  change a ∈ pathCuts w at hamem
  rw [pathCuts_eq_repeatPositions] at hamem
  simp only [List.mem_append, List.mem_singleton] at hamem
  rcases hamem with (ha0 | har) | haterm
  · omega
  · exact har
  · omega

/-- No global repeat lies strictly inside one adjacent-cut interval. -/
theorem no_repeat_between_pathCuts (w : Fin (n - 1) → Fin n) (hn : 2 ≤ n)
    (i : ℕ) (hi : i + 1 < (pathCuts w).length)
    (a b : ℕ) (ha : (pathCuts w)[i]? = some a)
    (hb : (pathCuts w)[i + 1]? = some b) {r : ℕ}
    (har : a < r) (hrb : r < b) : r ∉ repeatPositions w := by
  intro hr
  have hsorted := pathCuts_sorted w hn
  have hrmem : r ∈ pathCuts w := by
    rw [pathCuts_eq_repeatPositions]
    simp only [List.mem_append, List.mem_singleton]
    exact Or.inl (Or.inr hr)
  obtain ⟨j, hj, hrval⟩ := List.mem_iff_getElem.mp hrmem
  have hi0 : i < (pathCuts w).length := by omega
  have haval : (pathCuts w)[i]'hi0 = a := by
    have h := List.getElem?_eq_getElem hi0
    rw [ha] at h
    exact Option.some.inj h.symm
  have hbval : (pathCuts w)[i + 1]'hi = b := by
    have h := List.getElem?_eq_getElem hi
    rw [hb] at h
    exact Option.some.inj h.symm
  have hjLower : i < j := by
    apply (hsorted.getElem_lt_getElem_iff (hi := hi0) (hj := hj)).mp
    rw [haval, hrval]
    exact har
  have hjUpper : j < i + 1 := by
    apply (hsorted.getElem_lt_getElem_iff (hi := hj) (hj := hi)).mp
    rw [hrval, hbval]
    exact hrb
  omega

end CriticalTrees.FoataFuchs
