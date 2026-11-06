module

public import CriticalTrees.Tree.FoataFuchs.PathEdges

/-! # Bracketing each word position by its adjacent source path cuts -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- The inclusive repeat rank selects adjacent cuts with the word position
between them. The right cut may be the next repeat or the terminal boundary. -/
theorem pathCuts_rank_bracket (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) :
    ∃ a b : ℕ,
      (pathCuts w)[repeatsThrough w k]? = some a ∧
      (pathCuts w)[repeatsThrough w k + 1]? = some b ∧
      a ≤ k.val ∧ k.val < b := by
  let rank := repeatsThrough w k
  let low := (repeatPositions w).filter (· ≤ k.val)
  let high := (repeatPositions w).filter (k.val < ·)
  let tail := high ++ [n - 1]
  have hlow : low.length = rank := by
    dsimp [low, rank]
    exact (repeatsThrough_eq_repeatPositions_filter_length w k).symm
  have hcuts : pathCuts w = [0] ++ (low ++ tail) := by
    dsimp [low, high, tail]
    simpa only [List.singleton_append, List.cons_append, List.nil_append,
      List.append_assoc] using
      pathCuts_split_at_position w k
  let b : ℕ := tail[0]'(by simp [tail])
  have hbcut : (pathCuts w)[rank + 1]? = some b := by
    rw [hcuts]
    have houter : 1 ≤ rank + 1 := by omega
    rw [List.getElem?_append_right houter]
    simp only [List.length_singleton]
    have hsub : rank + 1 - 1 = rank := by omega
    rw [hsub]
    rw [List.getElem?_append_right (by rw [hlow])]
    have hsub' : rank - low.length = 0 := by omega
    rw [hsub']
    rw [List.getElem?_eq_getElem (by simp [tail])]
  by_cases hrank : rank = 0
  · refine ⟨0, b, ?_, hbcut, Nat.zero_le _, ?_⟩
    · change (pathCuts w)[rank]? = some 0
      rw [hcuts, hrank]
      simp
    · cases hhigh : high with
      | nil =>
          have hb : b = n - 1 := by simp [b, tail, hhigh]
          rw [hb]
          exact k.isLt
      | cons x xs =>
          have hb : b = x := by simp [b, tail, hhigh]
          have hx : x ∈ high := by simp [hhigh]
          have hxFilter := List.mem_filter.mp hx
          have hkx : k.val < x := of_decide_eq_true hxFilter.2
          omega
  · have hrankPos : 0 < rank := Nat.pos_of_ne_zero hrank
    have hlast : rank - 1 < low.length := by rw [hlow]; omega
    let a : ℕ := low[rank - 1]'hlast
    have hacut : (pathCuts w)[rank]? = some a := by
      rw [hcuts]
      have houter : 1 ≤ rank := by omega
      rw [List.getElem?_append_right houter]
      simp only [List.length_singleton]
      rw [List.getElem?_append_left hlast]
      rw [List.getElem?_eq_getElem hlast]
    have haMem : a ∈ low := by
      dsimp [a]
      exact List.getElem_mem _
    have haFilter := List.mem_filter.mp haMem
    have hak : a ≤ k.val := of_decide_eq_true haFilter.2
    refine ⟨a, b, hacut, hbcut, hak, ?_⟩
    cases hhigh : high with
    | nil =>
        have hb : b = n - 1 := by simp [b, tail, hhigh]
        rw [hb]
        exact k.isLt
    | cons x xs =>
        have hb : b = x := by simp [b, tail, hhigh]
        have hx : x ∈ high := by simp [hhigh]
        have hxFilter := List.mem_filter.mp hx
        have hkx : k.val < x := of_decide_eq_true hxFilter.2
        omega

/-- A word position between two cuts occurs at its relative offset in the
corresponding explicit source path. -/
theorem sourcePath_word_position (d : Fin n → ℕ)
    (w : Fin (n - 1) → Fin n) (i a b : ℕ) (leaf : Fin n)
    (hstart : (pathCuts w)[i]? = some a)
    (hend : (pathCuts w)[i + 1]? = some b)
    (hleaf : (Compression.zeroLabels d)[i]? = some leaf)
    (k : Fin (n - 1)) (hak : a ≤ k.val) (hkb : k.val < b) :
    (sourcePath? d w i).bind (fun path => path[k.val - a]?) = some (w k) := by
  let seg := ((List.ofFn w).drop a).take (b - a)
  have hseg : k.val - a < seg.length := by
    dsimp [seg]
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  have hpath : sourcePath? d w i = some (seg ++ [leaf]) := by
    simp [sourcePath?, hstart, hend, hleaf, seg]
  rw [hpath]
  change (seg ++ [leaf])[k.val - a]? = some (w k)
  rw [List.getElem?_append_left hseg]
  rw [List.getElem?_eq_getElem hseg]
  apply congrArg some
  dsimp [seg]
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  apply congrArg w
  apply Fin.ext
  change a + (k.val - a) = k.val
  omega

end CriticalTrees.FoataFuchs

