module

public import CriticalTrees.Cauchy.MarkedForest

/-! # First-passage excursions are the ordered forest components

This bridges the explicit excursion decoder to the finite forest decoder,
without any independence claim or Vervaat attachment assumption.
-/

@[expose] public section
namespace CriticalTrees
namespace PlaneForest

@[simp] theorem increments_append (ts ss : PlaneForest) :
    increments (ts ++ ss) = increments ts ++ increments ss := by
  simp [increments]

/-- A nonempty forest first reaches minus its component count at its endpoint. -/
theorem isForestCode_increments {ts : PlaneForest} (h : ts ≠ []) :
    IsForestCode ts.length (increments ts) := by
  apply (isForestCode_iff_existsUnique (by have := List.length_pos_of_ne_nil h; omega) _).mpr
  exact ⟨ts, ⟨rfl, rfl⟩, fun ss hs => increments_injective hs.2⟩

end PlaneForest
namespace Cauchy

theorem firstPassage_eq_of_firstHit {xs : List ℤ} {k q : ℕ}
    (heq : (xs.take q).sum = -(k : ℤ))
    (hpre : ∀ i < q, -(k : ℤ) < (xs.take i).sum) : firstPassage xs k = q := by
  classical
  have he : ∃ i, (xs.take i).sum ≤ -(k : ℤ) := ⟨q, heq.le⟩
  simp only [firstPassage, dite_eq_left he]
  apply Nat.le_antisymm (Nat.find_min' he heq.le)
  by_contra hn
  have := hpre (Nat.find he) (by omega)
  have := Nat.find_spec he
  omega

@[simp] theorem firstPassage_zero (xs : List ℤ) : firstPassage xs 0 = 0 := by
  apply firstPassage_eq_of_firstHit <;> simp

/-- The first `k` excursions end exactly after the first `k` components. -/
theorem firstPassage_increments_take (ts : PlaneForest) {k : ℕ} (hk : k ≤ ts.length) :
    firstPassage (PlaneForest.increments ts) k = PlaneForest.size (ts.take k) := by
  by_cases hk0 : k = 0
  · subst k; simp [PlaneForest.size]
  have hn : ts.take k ≠ [] := by
    intro hn
    have hh := congrArg List.length hn
    simp only [List.length_take, List.length_nil, Nat.min_eq_left hk] at hh
    exact hk0 hh
  have hc := PlaneForest.isForestCode_increments hn
  have hlen : (ts.take k).length = k := by simp [hk]
  have hsplit : PlaneForest.increments ts =
      PlaneForest.increments (ts.take k) ++ PlaneForest.increments (ts.drop k) := by
    rw [← PlaneForest.increments_append, List.take_append_drop]
  have htake : (PlaneForest.increments ts).take (PlaneForest.size (ts.take k)) =
      PlaneForest.increments (ts.take k) := by
    rw [hsplit, ← PlaneForest.length_increments (ts.take k), List.take_left]
  apply firstPassage_eq_of_firstHit
  · rw [htake, hc.2.1, hlen]
  · intro i hi
    have hh := hc.2.2 i (by simpa using hi)
    rw [hlen] at hh
    rw [hsplit, List.take_append_of_le_length (by simpa using Nat.le_of_lt hi)]
    exact hh

/-- Parsing the first `k` excursions recovers precisely the first `k` components. -/
theorem firstPassageForest_increments (ts : PlaneForest) {k : ℕ} (hk : k ≤ ts.length) :
    firstPassageForest? (PlaneForest.increments ts) k = some (ts.take k) := by
  rw [firstPassageForest?, firstPassage_increments_take ts hk]
  have he : PlaneForest.increments ts =
      PlaneForest.increments (ts.take k) ++ PlaneForest.increments (ts.drop k) := by
    rw [← PlaneForest.increments_append, List.take_append_drop]
  rw [he, ← PlaneForest.length_increments (ts.take k), List.take_left]
  exact PlaneForest.ofIncrements?_increments _

/-- The concrete excursion decoder agrees with component lookup, in order. -/
theorem excursionTree_increments (ts : PlaneForest) {k : ℕ} (hk : k < ts.length) :
    excursionTree? (PlaneForest.increments ts) k = some ts[k] := by
  have he : ts.take (k + 1) = ts.take k ++ [ts[k]] := List.take_succ_eq_append_getElem hk
  have hs : PlaneForest.size (ts.take (k + 1)) =
      PlaneForest.size (ts.take k) + ts[k].size := by
    rw [he]
    simp only [PlaneForest.size, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
  have hsplit : PlaneForest.increments ts = PlaneForest.increments (ts.take k) ++
      ts[k].increments ++ PlaneForest.increments (ts.drop (k + 1)) := by
    have hh := congrArg PlaneForest.increments (List.take_append_drop (k + 1) ts)
    rw [he, PlaneForest.increments_append, PlaneForest.increments_append] at hh
    simpa [PlaneForest.increments, List.append_assoc] using hh.symm
  rw [excursionTree?, firstPassage_increments_take ts (by omega),
    firstPassage_increments_take ts (by omega), hs, Nat.add_sub_cancel_left]
  rw [hsplit, ← PlaneForest.length_increments (ts.take k), List.append_assoc,
    List.drop_left, ← PlaneTree.length_increments ts[k], List.take_left]
  exact PlaneTree.ofIncrements?_increments _

/-- Stopping after a reached level leaves all earlier first-passage times unchanged. -/
theorem firstPassage_take {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    {k r : ℕ} (hr : r ≤ xs.length) (hs : (xs.take r).sum ≤ -(k : ℤ)) :
    firstPassage (xs.take r) k = firstPassage xs k := by
  obtain ⟨_, heq, hpre⟩ := firstPassage_spec_of_prefix hge hr hs
  have hle : firstPassage xs k ≤ r := by
    have hex : ∃ i, (xs.take i).sum ≤ -(k : ℤ) := ⟨r, hs⟩
    have he : firstPassage xs k = Nat.find hex := by simp only [firstPassage, dite_eq_left hex]
    rw [he]
    exact Nat.find_min' hex hs
  apply firstPassage_eq_of_firstHit
  · simpa only [List.take_take, Nat.min_eq_left hle] using heq
  · intro i hi
    simpa only [List.take_take, Nat.min_eq_left (show i ≤ r by omega)] using hpre i hi

/-- Stopping after excursion `k` does not change that excursion's decoder. -/
theorem excursionTree_take {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    {k r : ℕ} (hr : r ≤ xs.length) (hs : (xs.take r).sum ≤ -((k + 1 : ℕ) : ℤ)) :
    excursionTree? (xs.take r) k = excursionTree? xs k := by
  have hsk : (xs.take r).sum ≤ -(k : ℤ) := by omega
  have hp := firstPassage_take hge hr hsk
  have hq := firstPassage_take hge hr hs
  have hle : firstPassage xs (k + 1) ≤ r := by
    have hex : ∃ i, (xs.take i).sum ≤ -((k + 1 : ℕ) : ℤ) := ⟨r, hs⟩
    have he : firstPassage xs (k + 1) = Nat.find hex := by simp only [firstPassage, dite_eq_left hex]
    rw [he]
    exact Nat.find_min' hex hs
  simp only [excursionTree?, hp, hq, List.drop_take, List.take_take,
    Nat.min_eq_left (show firstPassage xs (k + 1) - firstPassage xs k ≤ r - firstPassage xs k by omega)]

end Cauchy
end CriticalTrees
