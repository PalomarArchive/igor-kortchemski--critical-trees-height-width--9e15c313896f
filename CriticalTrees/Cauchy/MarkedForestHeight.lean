module

public import CriticalTrees.Tree.HeightFormula
public import CriticalTrees.Cauchy.MarkedForestDecomposition

/-! # Lexicographic height and reversed records at the artificial hub -/

@[expose] public section
namespace CriticalTrees

/-- The ancestor-minimum set only depends on the word up to the marked time. -/
theorem suffixMinimumIndices_congr_take {xs ys : List ℤ} {j : ℕ}
    (h : xs.take j = ys.take j) : suffixMinimumIndices xs j = suffixMinimumIndices ys j := by
  classical
  have hsum : ∀ k ≤ j, (xs.take k).sum = (ys.take k).sum := by
    intro k hk
    have hh := congrArg (fun zs : List ℤ => (zs.take k).sum) h
    simpa only [List.take_take, Nat.min_eq_left hk] using hh
  ext i
  simp only [suffixMinimumIndices, Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨hi, hm⟩ <;> refine ⟨hi, fun k hik hkj => ?_⟩
  · rw [← hsum i (by omega), ← hsum k hkj]
    exact hm k hik hkj
  · rw [hsum i (by omega), hsum k hkj]
    exact hm k hik hkj

private theorem sum_take_append_ge (a b : List ℤ) {k : ℕ} (hk : a.length ≤ k) :
    ((a ++ b).take k).sum = a.sum + (b.take (k - a.length)).sum := by
  rw [List.take_append, List.take_of_length_le hk, List.sum_append]

/-- A completed block with no interior suffix minima contributes just its root. -/
theorem card_suffixMinimumIndices_append_root (a b : List ℤ) (ha : 0 < a.length)
    (hinterior : ∀ i, 0 < i → i < a.length → a.sum < (a.take i).sum)
    (hnonneg : ∀ k ≤ (a ++ b).length, 0 ≤ ((a ++ b).take k).sum) :
    (suffixMinimumIndices (a ++ b) (a ++ b).length).card =
      (suffixMinimumIndices b b.length).card + 1 := by
  classical
  let A := suffixMinimumIndices (a ++ b) (a ++ b).length
  have hzero : 0 ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by simp only [List.length_append]; omega), ?_⟩
    intro k _ hk
    simpa using hnonneg k hk
  have hcard : (suffixMinimumIndices b b.length).card = (A.erase 0).card := by
    apply Finset.card_bij (fun i _ => a.length + i)
    · intro i hi
      obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi
      have hi := Finset.mem_range.mp hi
      apply Finset.mem_erase.mpr
      refine ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp only [List.length_append]; omega), ?_⟩⟩
      intro k hik hkj
      rw [sum_take_append_ge a b (by omega), sum_take_append_ge a b (by omega)]
      have hh := hm (k - a.length) (by omega) (by simp only [List.length_append] at hkj; omega)
      simp only [Nat.add_sub_cancel_left]
      omega
    · intro i _ j _ he
      omega
    · intro j hj
      obtain ⟨hj0, hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨hj, hm⟩ := Finset.mem_filter.mp hj
      have hj := Finset.mem_range.mp hj
      have haj : a.length ≤ j := by
        by_contra hn
        have hh := hinterior j (by omega) (by omega)
        have hh' := hm a.length (by omega) (by simp only [List.length_append]; omega)
        rw [List.take_append_of_le_length (by omega)] at hh'
        rw [List.take_append_of_le_length le_rfl, List.take_length] at hh'
        omega
      refine ⟨j - a.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp only [List.length_append] at hj; omega), ?_⟩, by omega⟩
      intro k hjk hkb
      have hh := hm (a.length + k) (by omega) (by simp only [List.length_append]; omega)
      rw [sum_take_append_ge a b haj, sum_take_append_ge a b (by omega)] at hh
      simp only [Nat.add_sub_cancel_left] at hh
      omega
  have hh := Finset.card_erase_add_one hzero
  change A.card = _
  omega

namespace PlaneTree

/-- Every prefix strictly before a valid marked vertex has nonnegative walk height. -/
theorem sum_take_beforeWord_nonneg {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v)
    {k : ℕ} (hk : k ≤ (t.beforeWord v).length) : 0 ≤ ((t.beforeWord v).take k).sum := by
  obtain ⟨s, hs⟩ := hv
  have he := increments_split_at_vertex hs
  have hlen : (t.beforeWord v).length < t.increments.length := by
    rw [he, List.length_append, List.length_append, length_increments]
    have := size_pos s
    omega
  have hh := sum_take_increments_nonneg t (lt_of_le_of_lt hk hlen)
  rwa [he, List.take_append_of_le_length (by simp only [List.length_append]; omega),
    List.take_append_of_le_length hk] at hh

/-- Le Gall's height formula at the DFS position of any valid marked address. -/
theorem length_eq_card_suffixMinimumIndices_beforeWord {t : PlaneTree} {v : List ℕ}
    (hv : t.IsVertex v) :
    v.length = (suffixMinimumIndices (t.beforeWord v) (t.beforeWord v).length).card := by
  induction v generalizing t with
  | nil => simp [beforeWord, suffixMinimumIndices]
  | cons i v ih =>
    obtain ⟨s, hs⟩ := hv
    cases hc : t.children[i]? with
    | none => simp [hc] at hs
    | some a =>
      have ha : a.IsVertex v := ⟨s, by simpa [hc] using hs⟩
      let A := ((t.rootDegree : ℤ) - 1) :: PlaneForest.increments (t.children.take i)
      have he : t.beforeWord (i :: v) = A ++ a.beforeWord v := by
        simp [A, beforeWord, hc]
      have hinterior : ∀ j, 0 < j → j < A.length → A.sum < (A.take j).sum := by
        intro j hj0 hj
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hh : -(i : ℤ) < ((PlaneForest.increments (t.children.take i)).take k).sum := by
          by_cases hi0 : i = 0
          · simp [A, hi0, PlaneForest.increments] at hj
          · have hi : i < t.children.length := (List.getElem?_eq_some_iff.mp hc).1
            have hn : t.children.take i ≠ [] := by
              intro hn
              have hh := congrArg List.length hn
              simp only [List.length_take, List.length_nil, Nat.min_eq_left (Nat.le_of_lt hi)] at hh
              exact hi0 hh
            have hh := (PlaneForest.isForestCode_increments hn).2.2 k (by simpa [A] using hj)
            simpa [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] using hh
        dsimp [A]
        simp only [PlaneForest.sum_increments,
          List.length_take]
        have hi : i < t.children.length := (List.getElem?_eq_some_iff.mp hc).1
        rw [Nat.min_eq_left (Nat.le_of_lt hi)]
        omega
      have hcount := card_suffixMinimumIndices_append_root A (a.beforeWord v)
        (by simp [A]) hinterior (by
          intro k hk
          rw [← he] at hk ⊢
          exact sum_take_beforeWord_nonneg ⟨s, hs⟩ hk)
      rw [← he] at hcount
      simpa only [List.length_cons, ih ha] using hcount.symm

end PlaneTree
end CriticalTrees
