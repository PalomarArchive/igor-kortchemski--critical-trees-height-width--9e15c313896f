module

public import CriticalTrees.Tree.Mirror
public import CriticalTrees.Tree.ForestCycle
public import CriticalTrees.Walk.Vervaat

/-! # Deterministic first-passage forests

This file supplies concrete finite first-passage forests for blueprint Lemma 15.
`firstPassage xs k` is the first hit of `-k` for downward skip-free words that
reach this level; its fallback is outside the word. The component indexed by
`k` below is the source's `τ_{k+1}` (zero-based list indexing).

The intrinsic corrected height sandwich and unique-hub mirror identities are
proved in Tree/SideForests and Tree/Mirror. The child/right forest identification is proved in
Cauchy/MarkedForestDecomposition, using Cauchy/MarkedForestComponents for the
ordered excursion correspondence and Cauchy/MarkedForestHub for uniqueness.
The ancestor/minimum height formula is proved in MarkedForestDFSHeight, and
the artificial-hub reversed-record depth identity in MarkedForestHubDepth;
these are proved downstream, rather than assumed by the forest decoding API.
-/

@[expose] public section
namespace CriticalTrees
namespace PlaneForest

/-- Decode a finite forest from downward skip-free increments. -/
def ofIncrements? (xs : List ℤ) : Option PlaneForest :=
  if ∀ x ∈ xs, -1 ≤ x then ofDegrees? (xs.map (fun x => (x + 1).toNat)) else none

private theorem increments_eq_map_degrees (ts : PlaneForest) :
    increments ts = (degrees ts).map (fun (d : ℕ) => (d : ℤ) - 1) := by
  simp only [increments, degrees, List.map_flatten, List.map_map]
  rfl

@[simp] theorem ofIncrements?_increments (ts : PlaneForest) :
    ofIncrements? (increments ts) = some ts := by
  have hge : ∀ x ∈ increments ts, -1 ≤ x := by
    intro x hx
    obtain ⟨ys, hys, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hys
    exact t.neg_one_le_increment hx
  rw [ofIncrements?, ite_eq_left hge, increments_eq_map_degrees]
  simp [List.map_map, Function.comp_def, ofDegrees?_degrees]

theorem increments_ofIncrements? {xs : List ℤ} {ts : PlaneForest}
    (h : ofIncrements? xs = some ts) : increments ts = xs := by
  by_cases hge : ∀ x ∈ xs, -1 ≤ x
  · rw [ofIncrements?, ite_eq_left hge] at h
    rw [increments_eq_map_degrees, ofDegrees?_eq_some_iff.mp h, List.map_map]
    calc
      _ = xs.map id := by
        apply List.map_congr_left
        intro x hx
        have : 0 ≤ x + 1 := by have := hge x hx; omega
        simp only [Function.comp_apply, Int.toNat_of_nonneg this, id_eq]
        omega
      _ = xs := List.map_id xs
  · simp [ofIncrements?, hge] at h

theorem ofIncrements?_eq_some_iff {xs : List ℤ} {ts : PlaneForest} :
    ofIncrements? xs = some ts ↔ increments ts = xs := by
  constructor
  · exact increments_ofIncrements?
  · rintro rfl; exact ofIncrements?_increments ts

/-- Successful parsing of every first-passage word, with exact component count. -/
theorem exists_decode_of_isForestCode {k : ℕ} (hk : 1 ≤ k) {xs : List ℤ}
    (h : IsForestCode k xs) :
    ∃ ts, ofIncrements? xs = some ts ∧ ts.length = k ∧ increments ts = xs := by
  obtain ⟨ts, ⟨hlen, hinc⟩, _⟩ := (isForestCode_iff_existsUnique hk xs).mp h
  exact ⟨ts, ofIncrements?_eq_some_iff.mpr hinc, hlen, hinc⟩

end PlaneForest
namespace Cauchy

/-- First passage to `-k` or below; the fallback is outside the word. -/
noncomputable def firstPassage (xs : List ℤ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, (xs.take i).sum ≤ -(k : ℤ) then Nat.find h else xs.length + 1

/-- Skip-free passage is an exact first hit, and occurs within the word. -/
theorem firstPassage_spec_of_prefix {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    {k b : ℕ} (hb : b ≤ xs.length) (hk : (xs.take b).sum ≤ -(k : ℤ)) :
    firstPassage xs k ≤ xs.length ∧
      (xs.take (firstPassage xs k)).sum = -(k : ℤ) ∧
      ∀ i < firstPassage xs k, -(k : ℤ) < (xs.take i).sum := by
  classical
  have hex : ∃ i, (xs.take i).sum ≤ -(k : ℤ) := ⟨b, hk⟩
  obtain ⟨l, hl, he, hpre⟩ := exists_first_sum_take_eq hge (by omega : -(k : ℤ) ≤ 0)
    (b := b) hk
  have hfind : Nat.find hex = l := by
    apply Nat.le_antisymm (Nat.find_min' hex he.le)
    by_contra hn
    have := hpre (Nat.find hex) (by omega)
    have := Nat.find_spec hex
    omega
  simp only [firstPassage, dite_eq_left hex, hfind]
  exact ⟨hl.trans hb, he, hpre⟩

theorem firstPassage_spec {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    {k : ℕ} (hk : xs.sum ≤ -(k : ℤ)) :
    firstPassage xs k ≤ xs.length ∧
      (xs.take (firstPassage xs k)).sum = -(k : ℤ) ∧
      ∀ i < firstPassage xs k, -(k : ℤ) < (xs.take i).sum :=
  firstPassage_spec_of_prefix hge (b := xs.length) le_rfl (by simpa using hk)

/-- The canonical prefix forest, stopped at the first hit of `-k`. -/
noncomputable def firstPassageForest? (xs : List ℤ) (k : ℕ) : Option PlaneForest :=
  PlaneForest.ofIncrements? (xs.take (firstPassage xs k))

/-- The source excursion `τ_{k+1}`, indexed from zero, as an explicit decoder. -/
noncomputable def excursionTree? (xs : List ℤ) (k : ℕ) : Option PlaneTree :=
  PlaneTree.ofIncrements? ((xs.drop (firstPassage xs k)).take
    (firstPassage xs (k + 1) - firstPassage xs k))

/-- Exact finite forest coding, ready for an iid-forest law to be applied later. -/
theorem firstPassageForest_spec {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    {k : ℕ} (hk : 1 ≤ k) (hs : xs.sum ≤ -(k : ℤ)) :
    ∃ ts, firstPassageForest? xs k = some ts ∧ ts.length = k ∧
      PlaneForest.increments ts = xs.take (firstPassage xs k) := by
  obtain ⟨hle, heq, hpre⟩ := firstPassage_spec hge hs
  apply PlaneForest.exists_decode_of_isForestCode hk
  refine ⟨fun x hx => hge x (List.mem_of_mem_take hx), heq, ?_⟩
  intro i hi
  have hi' : i < firstPassage xs k := by simpa [List.length_take, Nat.min_eq_left hle] using hi
  simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi')] using hpre i hi'

/-- The prefix variant also covers a level below the final position, in
particular the running minimum used by the source's right forest. -/
theorem firstPassageForest_spec_of_prefix {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    {k b : ℕ} (hk : 1 ≤ k) (hb : b ≤ xs.length)
    (hs : (xs.take b).sum ≤ -(k : ℤ)) :
    ∃ ts, firstPassageForest? xs k = some ts ∧ ts.length = k ∧
      PlaneForest.increments ts = xs.take (firstPassage xs k) := by
  obtain ⟨hle, heq, hpre⟩ := firstPassage_spec_of_prefix hge hb hs
  apply PlaneForest.exists_decode_of_isForestCode hk
  refine ⟨fun x hx => hge x (List.mem_of_mem_take hx), heq, ?_⟩
  intro i hi
  have hi' : i < firstPassage xs k := by simpa [List.length_take, Nat.min_eq_left hle] using hi
  simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi')] using hpre i hi'

/-- Prefix sums in an interval are differences of the original prefix sums. -/
private theorem sum_take_drop (xs : List ℤ) (p q : ℕ) :
    ((xs.drop p).take q).sum = (xs.take (p + q)).sum - (xs.take p).sum := by
  have hh := List.sum_take_add_sum_drop (xs.take (p + q)) p
  rw [List.take_take, Nat.min_eq_left (by omega), ← List.take_drop] at hh
  omega

/-- Every consecutive pair of first hits delimits a genuine tree excursion. -/
theorem excursionTree_spec_of_prefix {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    {k b : ℕ} (hb : b ≤ xs.length) (hs : (xs.take b).sum ≤ -((k + 1 : ℕ) : ℤ)) :
    ∃ t, excursionTree? xs k = some t ∧
      t.increments = (xs.drop (firstPassage xs k)).take
        (firstPassage xs (k + 1) - firstPassage xs k) := by
  have hsk : (xs.take b).sum ≤ -(k : ℤ) := by omega
  obtain ⟨hp, hsp, _⟩ := firstPassage_spec_of_prefix hge hb hsk
  obtain ⟨hq, hsq, hpreq⟩ := firstPassage_spec_of_prefix hge hb hs
  have hpq : firstPassage xs k ≤ firstPassage xs (k + 1) := by
    have he : ∃ i, (xs.take i).sum ≤ -(k : ℤ) := ⟨b, hsk⟩
    have hpfind : firstPassage xs k = Nat.find he := by
      simp only [firstPassage, dite_eq_left he]
    rw [hpfind]
    exact Nat.find_min' he (by omega)
  have hlt : firstPassage xs k < firstPassage xs (k + 1) := by
    by_contra hn
    have he : firstPassage xs k = firstPassage xs (k + 1) := by omega
    rw [he] at hsp
    omega
  let ys := (xs.drop (firstPassage xs k)).take
    (firstPassage xs (k + 1) - firstPassage xs k)
  have hexc : IsTreeExcursion ys := by
    refine ⟨fun x hx => hge x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), ?_, ?_⟩
    · dsimp [ys]
      rw [sum_take_drop, Nat.add_sub_cancel' hpq, hsq, hsp]
      omega
    · intro i hi
      have hi' : firstPassage xs k + i < firstPassage xs (k + 1) := by
        have : i < firstPassage xs (k + 1) - firstPassage xs k :=
          lt_of_lt_of_le hi (List.length_take_le _ _)
        omega
      have hh := hpreq (firstPassage xs k + i) hi'
      dsimp [ys]
      rw [List.take_take, Nat.min_eq_left (by
        have := List.length_take_le (firstPassage xs (k + 1) - firstPassage xs k)
          (xs.drop (firstPassage xs k))
        omega), sum_take_drop, hsp]
      omega
  obtain ⟨t, ht⟩ := PlaneTree.exists_ofIncrements?_eq_some ys hexc
  exact ⟨t, ht, PlaneTree.increments_ofIncrements? ht⟩

end Cauchy
end CriticalTrees
