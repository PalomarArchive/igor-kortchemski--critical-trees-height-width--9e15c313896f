module

public import CriticalTrees.Cauchy.WidthLimit
public import CriticalTrees.Cauchy.MarkedForestHubDepth
public import CriticalTrees.Cauchy.MarkedForestDecomposition

/-! # Deterministic good-event facts for the height of the artificial tree

Word-level consequences of `markedTree_forests` and the hub-depth formula: the hub depth is
a reversed weak-record count, the hub-child and right forests consist of the first
excursions of the word, and the height sandwich of `Tree/SideForests`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The earliest global minimum of a finite walk exists. -/
theorem exists_isFirstMinimum (xs : List ℤ) : ∃ r, IsFirstMinimum xs r := by
  classical
  have hex : ∃ j, j ≤ xs.length ∧ ∀ i ≤ xs.length, (xs.take j).sum ≤ (xs.take i).sum := by
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (xs.length + 1))
      (fun i => (xs.take i).sum) ⟨0, by simp⟩
    exact ⟨j, by have := Finset.mem_range.mp hj; omega, fun i hi =>
      hmin i (Finset.mem_range.mpr (by omega))⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
  intro i hi
  by_contra hno
  push Not at hno
  have hle : i ≤ xs.length := by have := (Nat.find_spec hex).1; omega
  have : ∀ k ≤ xs.length, (xs.take i).sum ≤ (xs.take k).sum := fun k hk =>
    hno.trans ((Nat.find_spec hex).2 k hk)
  exact absurd (Nat.find_min hex hi) (by push Not; exact ⟨hle, this⟩)

theorem exists_mem_of_forestHeight_ge {F : PlaneForest} {H : ℕ} (hH : 1 ≤ H)
    (h : H ≤ PlaneForest.height F) : ∃ s ∈ F, H ≤ s.height := by
  by_contra hno
  push Not at hno
  have := (PlaneForest.height_le_iff F (H - 1)).mpr (fun s hs => by have := hno s hs; omega)
  omega

/-- Word-level deterministic facts on the good event. -/
theorem marked_height_facts {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) (hsmall : ∀ x ∈ xs, x + 1 < -xs.sum)
    {Kn K : ℕ} (hM : ∀ i ≤ xs.length, -(Kn : ℤ) ≤ (xs.take i).sum)
    (hD : K ≤ (-xs.sum).toNat) :
    ∃ t, PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge (by omega))) = some t ∧
      t.UniqueMaxDegree ∧ t.hub.length = (reversedWeakRecordIndices xs).card ∧
      (∀ H : ℕ, 1 ≤ H → (H ≤ t.childMaxHeight t.hub ∨ H ≤ t.rightSideHeight t.hub) →
         ∃ k < Kn, ∃ s, excursionTree? xs k = some s ∧ H ≤ s.height) ∧
      (∀ H : ℕ, t.childMaxHeight t.hub < H →
         ∀ k < K, ∃ s, excursionTree? xs k = some s ∧ s.height < H) := by
  obtain ⟨r, hr⟩ := exists_isFirstMinimum xs
  obtain ⟨t, ht⟩ := exists_markedTree xs hge (by omega)
  have hforests := markedTree_forests hge hs hsmall hr ht
  obtain ⟨s, ts, _, _, _, _, hlen, _, _, _, hcm, hrh, hexc⟩ := hforests
  have hMle : (-(xs.take r).sum).toNat ≤ Kn := by
    have := hM r hr.1
    omega
  have hDM : (-xs.sum).toNat ≤ (-(xs.take r).sum).toNat := by
    have := hr.2.2 xs.length le_rfl
    simp only [List.take_length] at this
    omega
  refine ⟨t, ht, (markedTree_hub hge hs hsmall ht).2.2,
    markedTree_hub_depth_reversedWeakRecords hge hs hsmall hr ht, ?_, ?_⟩
  · intro H hH hcase
    have hF : ∃ F, (F = ts.take (-xs.sum).toNat ∨ F = ts.drop (-xs.sum).toNat) ∧
        H ≤ PlaneForest.height F := by
      rcases hcase with h | h
      · exact ⟨_, Or.inl rfl, by rw [← hcm]; exact h⟩
      · exact ⟨_, Or.inr rfl, by rw [← hrh]; exact h⟩
    obtain ⟨F, hFe, hFH⟩ := hF
    obtain ⟨s', hs'F, hs'H⟩ := exists_mem_of_forestHeight_ge hH hFH
    have hs'ts : s' ∈ ts := by
      rcases hFe with rfl | rfl
      · exact List.mem_of_mem_take hs'F
      · exact List.mem_of_mem_drop hs'F
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs'ts
    exact ⟨k, by omega, _, hexc k hk, hs'H⟩
  · intro H hH k hk
    have hkts : k < ts.length := by omega
    refine ⟨ts[k], hexc k hkts, ?_⟩
    have hmem : ts[k] ∈ ts.take (-xs.sum).toNat :=
      List.mem_take_iff_getElem.mpr ⟨k, by simp; omega, rfl⟩
    exact lt_of_le_of_lt (hcm ▸ PlaneForest.le_height hmem) hH


theorem vervaatWord_congr {n m : ℕ} (x : bridgeWords n) (y : bridgeWords m)
    (h : x.val = y.val) : vervaatWord x = vervaatWord y := by
  have hnm : n = m := by rw [← x.property.1, ← y.property.1, h]
  subst hnm
  have : x = y := Subtype.ext h
  rw [this]

/-- The deterministic good event for the artificial excursion: all the facts needed for the
height estimate, from closeness of the walk to the line `-(j/n) b`. -/
theorem artificial_height_facts {n : ℕ} (hn : 8 ≤ n) (ω : Fin (n - 1) → ℕ) {b ε₀ : ℝ}
    (hb : 16 ≤ b) (hε₀ : 0 < ε₀) (hε8 : ε₀ ≤ 1 / 8)
    (E : ∀ j : ℕ, j ≤ n - 1 → |(walkSum ω j : ℝ) + (j : ℝ) / n * b| ≤ ε₀ * b) :
    ∃ t, PlaneTree.ofIncrements? (artificialWord n ω) = some t ∧
      t.UniqueMaxDegree ∧ t.hub.length = (reversedWeakRecordIndices (stepWord ω)).card ∧
      (∀ H : ℕ, 1 ≤ H → (H ≤ t.childMaxHeight t.hub ∨ H ≤ t.rightSideHeight t.hub) →
         ∃ k < ⌈2 * b⌉₊, ∃ s, excursionTree? (stepWord ω) k = some s ∧ H ≤ s.height) ∧
      (∀ H : ℕ, t.childMaxHeight t.hub < H →
         ∀ k < ⌊b / 4⌋₊, ∃ s, excursionTree? (stepWord ω) k = some s ∧ s.height < H) := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hcastm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hlen : (stepWord ω).length = n - 1 := by simp [stepWord]
  have hge : ∀ x ∈ stepWord ω, -1 ≤ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    omega
  have hT : ∀ i ≤ n - 1, (((stepWord ω).take i).sum : ℝ) = (walkSum ω i : ℝ) := by
    intro i hi
    rw [take_stepWord_sum ω i hi]
  have hsumS : (stepWord ω).sum = walkSum ω (n - 1) := by
    have h := take_stepWord_sum ω (n - 1) le_rfl
    rwa [List.take_of_length_le (by omega)] at h
  have hSlow : ∀ j, j ≤ n - 1 → -((1 + ε₀) * b) ≤ (walkSum ω j : ℝ) := by
    intro j hj
    have h := (abs_le.mp (E j hj)).1
    have hjn : (j : ℝ) / n ≤ 1 := by
      rw [div_le_one hnpos]; exact_mod_cast (by omega : j ≤ n)
    have : (j : ℝ) / n * b ≤ b := by nlinarith
    linarith
  have hfrac : (7 : ℝ) / 8 ≤ ((n - 1 : ℕ) : ℝ) / n := by
    rw [hcastm, le_div_iff₀ hnpos]; linarith
  have hSm : (walkSum ω (n - 1) : ℝ) ≤ -(3 / 4 * b) := by
    have h := (abs_le.mp (E (n - 1) le_rfl)).2
    have : (7 : ℝ) / 8 * b ≤ ((n - 1 : ℕ) : ℝ) / n * b :=
      mul_le_mul_of_nonneg_right hfrac (by linarith)
    nlinarith
  have hs : (stepWord ω).sum < -1 := by
    rw [hsumS]
    have : (walkSum ω (n - 1) : ℝ) < -1 := by linarith
    exact_mod_cast this
  have hsmall : ∀ x ∈ stepWord ω, x + 1 < -(stepWord ω).sum := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < n - 1 := by simpa [hlen] using hi
    have hstep := List.sum_take_succ (stepWord ω) i hi
    have h1 := hT (i + 1) (by omega)
    have h0 := hT i (by omega)
    have hstepR : (((stepWord ω)[i] : ℤ) : ℝ) =
        (walkSum ω (i + 1) : ℝ) - (walkSum ω i : ℝ) := by
      rw [← h1, ← h0, hstep]; push_cast; ring
    have e1 := (abs_le.mp (E (i + 1) (by omega))).2
    have e0 := (abs_le.mp (E i (by omega))).1
    have hdr : (0 : ℝ) ≤ b / n := by positivity
    have hdiv : ((i + 1 : ℕ) : ℝ) / n * b - (i : ℝ) / n * b = b / n := by
      push_cast; field_simp; ring
    have hx4 : (((stepWord ω)[i] : ℤ) : ℝ) ≤ 2 * ε₀ * b := by
      rw [hstepR]; nlinarith
    rw [hsumS]
    have : (((stepWord ω)[i] : ℤ) : ℝ) + 1 < -(walkSum ω (n - 1) : ℝ) := by nlinarith
    exact_mod_cast this
  have hM : ∀ i ≤ (stepWord ω).length, -(⌈2 * b⌉₊ : ℤ) ≤ ((stepWord ω).take i).sum := by
    intro i hi
    rw [hlen] at hi
    have h := hSlow i hi
    have h2 := hT i hi
    have h3 : (2 * b : ℝ) ≤ (⌈2 * b⌉₊ : ℝ) := Nat.le_ceil _
    have : -((⌈2 * b⌉₊ : ℤ) : ℝ) ≤ (((stepWord ω).take i).sum : ℝ) := by
      rw [Int.cast_natCast, h2]; nlinarith
    have h4 : -((⌈2 * b⌉₊ : ℤ) : ℝ) = (((-(⌈2 * b⌉₊ : ℤ)) : ℤ) : ℝ) := by push_cast; ring
    rw [h4] at this
    exact_mod_cast this
  have hD : ⌊b / 4⌋₊ ≤ (-(stepWord ω).sum).toNat := by
    have h3 : (⌊b / 4⌋₊ : ℝ) ≤ b / 4 := Nat.floor_le (by linarith)
    have : ((⌊b / 4⌋₊ : ℤ) : ℝ) ≤ ((-(stepWord ω).sum : ℤ) : ℝ) := by
      rw [hsumS]; push_cast; linarith
    have : (⌊b / 4⌋₊ : ℤ) ≤ -(stepWord ω).sum := by exact_mod_cast this
    omega
  obtain ⟨t, ht, hrest⟩ := marked_height_facts hge hs hsmall hM hD
  have hS0 : (stepWord ω).sum ≤ 0 := by omega
  have hmem := append_mem_bridgeWords (by omega : 1 ≤ n) ω hS0
  have hart : artificialWord n ω =
      vervaatWord (markedBridge (stepWord ω) hge hS0) := by
    rw [artificialWord_eq_vervaat ω hmem]
    exact vervaatWord_congr _ _ rfl
  refine ⟨t, ?_, hrest⟩
  rw [hart]
  convert ht

end CriticalTrees.Cauchy
