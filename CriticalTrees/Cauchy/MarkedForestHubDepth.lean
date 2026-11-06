module

public import CriticalTrees.Cauchy.MarkedForestDFSHeight

/-! # The artificial hub depth is the reversed weak-record count

The walk-algebra sets are defined in Tree/HeightFormula. The depth formula uses
the generic valid-address height theorem in MarkedForestHeight, with no
probabilistic assumptions.
-/

@[expose] public section
namespace CriticalTrees

private theorem sum_take_drop_prefix (xs : List ℤ) (r k : ℕ) :
    ((xs.drop r).take k).sum = (xs.take (r + k)).sum - (xs.take r).sum := by
  have hh := List.sum_take_add_sum_drop (xs.take (r + k)) r
  rw [List.take_take, Nat.min_eq_left (by omega), ← List.take_drop] at hh
  omega

/-- At a first global minimum, dropping the earlier prefix preserves the
endpoint suffix-minimum count. -/
theorem card_suffixMinimumIndices_drop_firstMinimum {xs : List ℤ} {r : ℕ}
    (hr : r ≤ xs.length) (hfirst : ∀ i < r, (xs.take r).sum < (xs.take i).sum) :
    (suffixMinimumIndices (xs.drop r) (xs.drop r).length).card =
      (suffixMinimumIndices xs xs.length).card := by
  classical
  apply Finset.card_bij (fun i _ => r + i)
  · intro i hi
    obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi
    have hi := Finset.mem_range.mp hi
    simp only [List.length_drop] at hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro k hik hkm
    have hh := hm (k - r) (by omega) (by simp only [List.length_drop]; omega)
    rw [sum_take_drop_prefix, sum_take_drop_prefix] at hh
    rw [show r + (k - r) = k by omega] at hh
    omega
  · intro i _ j _ he
    omega
  · intro j hj
    obtain ⟨hj, hm⟩ := Finset.mem_filter.mp hj
    have hj := Finset.mem_range.mp hj
    have hrj : r ≤ j := by
      by_contra hn
      have := hfirst j (by omega)
      have := hm r (by omega) hr
      omega
    refine ⟨j - r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega), ?_⟩, by omega⟩
    intro k hjk hkn
    have hh := hm (r + k) (by omega) (by simp only [List.length_drop] at hkn; omega)
    rw [sum_take_drop_prefix, sum_take_drop_prefix, show r + (j - r) = j by omega]
    omega

namespace Cauchy

/-- The hub is visited exactly after the tail starting at the first minimum. -/
theorem markedTree_beforeWord {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) (hsmall : ∀ x ∈ xs, x + 1 < -xs.sum)
    {r : ℕ} (hr : IsFirstMinimum xs r) {t : PlaneTree}
    (ht : PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge (by omega))) = some t) :
    t.beforeWord t.hub = xs.drop r := by
  obtain ⟨s, ts, hfr, hdeg, _, _, _, hcode, hleft, hright, _⟩ :=
    markedTree_forests hge hs hsmall hr ht
  have hwhole : PlaneForest.increments (s.children ++ t.rightSideForest t.hub) = xs.take r := by
    rw [hleft, hright, List.take_append_drop, hcode]
  have hnat : ((-xs.sum).toNat : ℤ) = -xs.sum := Int.toNat_of_nonneg (by omega)
  have hstep : (s.rootDegree : ℤ) - 1 = -1 - xs.sum := by rw [hdeg, hnat]; omega
  have hh := PlaneTree.increments_split_at_vertex_step hfr
  rw [PlaneTree.increments_ofIncrements? ht, markedBridge_vervaat_split hge hs hr,
    hstep, hwhole] at hh
  have he : (xs.drop r ++ [-1 - xs.sum]) ++ xs.take r =
      (t.beforeWord t.hub ++ [-1 - xs.sum]) ++ xs.take r := by
    simpa only [List.append_assoc, List.singleton_append] using hh
  exact (List.append_cancel_right (List.append_cancel_right he)).symm

/-- The artificial jump vertex has actual DFS index `m - r`. -/
theorem markedTree_hub_dfsIndex {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) (hsmall : ∀ x ∈ xs, x + 1 < -xs.sum)
    {r : ℕ} (hr : IsFirstMinimum xs r) {t : PlaneTree}
    (ht : PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge (by omega))) = some t) :
    t.vertices.idxOf t.hub = xs.length - r := by
  rw [← PlaneTree.beforeWord_length_eq_idxOf (PlaneTree.hub_spec t).1,
    markedTree_beforeWord hge hs hsmall hr ht, List.length_drop]

/-- Blueprint Lemma 11, in the suffix-minimum form (including the endpoint). -/
theorem markedTree_hub_depth_suffixMinima {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) (hsmall : ∀ x ∈ xs, x + 1 < -xs.sum)
    {r : ℕ} (hr : IsFirstMinimum xs r) {t : PlaneTree}
    (ht : PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge (by omega))) = some t) :
    t.hub.length = (suffixMinimumIndices xs xs.length).card := by
  rw [PlaneTree.length_eq_card_suffixMinimumIndices_beforeWord (PlaneTree.hub_spec t).1,
    markedTree_beforeWord hge hs hsmall hr ht]
  exact card_suffixMinimumIndices_drop_firstMinimum hr.1 hr.2.1

/-- Blueprint (19): positive-time weak records of `R_j = S_m - S_{m-j}`. -/
theorem markedTree_hub_depth_reversedWeakRecords {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) (hsmall : ∀ x ∈ xs, x + 1 < -xs.sum)
    {r : ℕ} (hr : IsFirstMinimum xs r) {t : PlaneTree}
    (ht : PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge (by omega))) = some t) :
    t.hub.length = (reversedWeakRecordIndices xs).card :=
  (markedTree_hub_depth_suffixMinima hge hs hsmall hr ht).trans
    (card_suffixMinimumIndices_eq_reversedWeakRecords xs)

/-- The equivalent source form, restricted to indices from the first minimum. -/
theorem markedTree_hub_depth_after_firstMinimum {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) (hsmall : ∀ x ∈ xs, x + 1 < -xs.sum)
    {r : ℕ} (hr : IsFirstMinimum xs r) {t : PlaneTree}
    (ht : PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge (by omega))) = some t) :
    t.hub.length = ((Finset.Ico r xs.length).filter
      (fun i => ∀ k, i ≤ k → k ≤ xs.length → (xs.take i).sum ≤ (xs.take k).sum)).card := by
  rw [markedTree_hub_depth_suffixMinima hge hs hsmall hr ht,
    suffixMinimumIndices_eq_after_firstMinimum hr.1 hr.2.1]

end Cauchy
end CriticalTrees
