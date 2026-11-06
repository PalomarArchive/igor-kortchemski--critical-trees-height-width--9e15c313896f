module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Binomial comparison for the eggs-in-one-basket argument

The numerator `i.choose k + i.choose (n-k)` counts the admissible subsets
contained in a fixed set of size `i`. Keeping the two cardinality families
tagged also covers the balanced case `k = n-k` without an exception.
-/

@[expose] public section

namespace CriticalTrees.Probability

/-- Double-count nested subsets, in the complementary form needed below. -/
theorem choose_complement_cross {n i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    i.choose k * n.choose i = n.choose k * (n - k).choose (n - i) := by
  by_cases hki : k ≤ i
  · have h := Nat.choose_mul (n := n) hki
    have heq : n - k - (i - k) = n - i := by omega
    rw [← heq, Nat.choose_symm (by omega : i - k ≤ n - k)]
    exact (Nat.mul_comm _ _).trans h
  · rw [Nat.choose_eq_zero_of_lt (by omega : i < k),
      Nat.choose_eq_zero_of_lt (by omega : n - k < n - i)]
    simp

/-- Moving one unit toward the larger basket increases the symmetric sum of
complementary binomial coefficients. -/
theorem choose_pair_le_step {n k m : ℕ} (hk : k < n) (hhalf : n - k - 1 ≤ k) :
    (n - k).choose m + k.choose m ≤
      (n - (k + 1)).choose m + (k + 1).choose m := by
  cases m with
  | zero => simp
  | succ m =>
    have hn : n - k = (n - k - 1) + 1 := by omega
    have heq : n - (k + 1) = n - k - 1 := by omega
    rw [hn, heq, Nat.choose_succ_succ', Nat.choose_succ_succ']
    have hmono := Nat.choose_le_choose m hhalf
    omega

/-- The adjacent-cardinality binomial CDF comparison (Lemma 29's scalar core).
The two tagged families each have size `n.choose k`; the factor two cancels. -/
theorem eggsBasket_ratio_step {n i k : ℕ} (hi : i ≤ n) (hk : k < n)
    (hhalf : n - k - 1 ≤ k) :
    ((i.choose k : ℝ) + i.choose (n - k)) / n.choose k ≤
      ((i.choose (k + 1) : ℝ) + i.choose (n - (k + 1))) / n.choose (k + 1) := by
  have hpos (j : ℕ) (hj : j ≤ n) : (0 : ℝ) < n.choose j := by
    exact_mod_cast Nat.choose_pos hj
  have hcross (j : ℕ) (hj : j ≤ n) :
      (((i.choose j : ℝ) + i.choose (n - j)) / n.choose j) =
        (((n - j).choose (n - i) : ℝ) + j.choose (n - i)) / n.choose i := by
    have h₁ : (i.choose j : ℝ) * n.choose i =
        n.choose j * (n - j).choose (n - i) := by
      exact_mod_cast choose_complement_cross hi hj
    have h₂ : (i.choose (n - j) : ℝ) * n.choose i =
        n.choose j * j.choose (n - i) := by
      have hh := choose_complement_cross hi (Nat.sub_le n j)
      rw [Nat.sub_sub_self hj, Nat.choose_symm hj] at hh
      exact_mod_cast hh
    apply (div_eq_div_iff (ne_of_gt (hpos j hj)) (ne_of_gt (hpos i hi))).mpr
    nlinarith
  rw [hcross k (by omega), hcross (k + 1) (by omega)]
  apply div_le_div_of_nonneg_right _ (le_of_lt (hpos i hi))
  exact_mod_cast choose_pair_le_step (m := n - i) hk hhalf

/-- Iterate the adjacent comparison. -/
theorem eggsBasket_ratio_mono {n i k l : ℕ} (hi : i ≤ n) (hkl : k ≤ l)
    (hl : l ≤ n) (hhalf : n - k - 1 ≤ k) :
    ((i.choose k : ℝ) + i.choose (n - k)) / n.choose k ≤
      ((i.choose l : ℝ) + i.choose (n - l)) / n.choose l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    exact (ih (by omega)).trans (eggsBasket_ratio_step hi (by omega) (by omega))

/-- Pascal's identity gives the normalization for the ground set of size `n-1`. -/
theorem choose_pair_pred {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n - 1).choose k + (n - 1).choose (n - k) = n.choose k := by
  cases k with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
  | succ k =>
    have heq : n - (k + 1) = n - 1 - k := by omega
    rw [heq, Nat.choose_symm (by omega : k ≤ n - 1),
      Nat.choose_succ_right n k hn, Nat.add_comm]

/-- The event that a chosen subset lies inside a predicate's truth set. -/
theorem card_powersetCard_filter_all {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (p : α → Prop) [DecidablePred p] :
    ((s.powersetCard k).filter (fun A => ∀ a ∈ A, p a)).card =
      (s.filter p).card.choose k := by
  have heq : (s.powersetCard k).filter (fun A => ∀ a ∈ A, p a) =
      (s.filter p).powersetCard k := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hp⟩
      exact ⟨fun a ha => Finset.mem_filter.mpr ⟨hsub ha, hp a ha⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun a ha => (Finset.mem_filter.mp (hsub ha)).1, hcard⟩,
        fun a ha => (Finset.mem_filter.mp (hsub ha)).2⟩
  rw [heq, Finset.card_powersetCard]

/-- Fraction of the two tagged subset families satisfying an event. Tags retain
the correct uniform pushforward even when the cardinalities coincide. -/
noncomputable def basketFraction {α : Type*} [DecidableEq α]
    (s : Finset α) (k l : ℕ) (p : α → Prop) [DecidablePred p] : ℝ :=
  ((((s.powersetCard k).filter (fun A => ∀ a ∈ A, p a)).card : ℝ) +
    ((s.powersetCard l).filter (fun A => ∀ a ∈ A, p a)).card) /
    ((s.powersetCard k).card + (s.powersetCard l).card)

/-- Lemma 29.1 in finite-subset event form. Choosing a threshold predicate gives
the maximum comparison for every nonnegative threshold, including ties. -/
theorem eggsBasket_subsets {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] {k l : ℕ}
    (hkl : k ≤ l) (hl : l ≤ s.card) (hhalf : s.card - k - 1 ≤ k) :
    basketFraction s k (s.card - k) p ≤ basketFraction s l (s.card - l) p := by
  unfold basketFraction
  simp only [card_powersetCard_filter_all, Finset.card_powersetCard]
  rw [Nat.choose_symm (by omega : k ≤ s.card), Nat.choose_symm hl,
    ← mul_two, ← mul_two, div_mul_eq_div_div, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    (eggsBasket_ratio_mono (Finset.card_filter_le s p) hkl hl hhalf) (by norm_num)

/-- Lemma 29.2: the same two complementary sizes in a ground set with one
element removed. Pascal's identity replaces the conditioning argument. -/
theorem eggsBasket_subsets_pred {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] {k l : ℕ}
    (hkl : k ≤ l) (hl : l ≤ s.card + 1) (hhalf : s.card + 1 - k - 1 ≤ k) :
    basketFraction s k (s.card + 1 - k) p ≤
      basketFraction s l (s.card + 1 - l) p := by
  unfold basketFraction
  simp only [card_powersetCard_filter_all, Finset.card_powersetCard]
  have hden (j : ℕ) (hj : j ≤ s.card + 1) :
      (s.card.choose j : ℝ) + s.card.choose (s.card + 1 - j) =
        (s.card + 1).choose j := by
    exact_mod_cast choose_pair_pred (by omega : 0 < s.card + 1) hj
  rw [hden k (by omega), hden l hl]
  exact eggsBasket_ratio_mono ((Finset.card_filter_le s p).trans (by omega)) hkl hl hhalf

/-- The tagged experiment has exactly the same event fraction as the uniform
law on the union, including equal cardinalities and empty families. -/
theorem basketFraction_eq_union {α : Type*} [DecidableEq α]
    (s : Finset α) (k l : ℕ) (p : α → Prop) [DecidablePred p] :
    basketFraction s k l p =
      ((((s.powersetCard k ∪ s.powersetCard l).filter
        (fun A => ∀ a ∈ A, p a)).card : ℝ) /
        (s.powersetCard k ∪ s.powersetCard l).card) := by
  classical
  by_cases hkl : k = l
  · subst l
    unfold basketFraction
    rw [Finset.union_self, ← mul_two, ← mul_two]
    exact mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)
  · have hd : Disjoint (s.powersetCard k) (s.powersetCard l) := by
      apply Finset.disjoint_left.mpr
      intro A hk hl
      exact hkl ((Finset.mem_powersetCard.mp hk).2.symm.trans
        (Finset.mem_powersetCard.mp hl).2)
    unfold basketFraction
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hd), Finset.card_union_of_disjoint hd, Nat.cast_add,
      Nat.cast_add]

/-- The actual finite maximum CDF for the uniform law on the union of sizes
`k` and `l`, with empty maximum equal to zero. -/
theorem basketFraction_eq_maxCDF {α : Type*} [DecidableEq α]
    (s : Finset α) (k l : ℕ) (a : α → ℕ) (t : ℕ) :
    basketFraction s k l (fun v => a v ≤ t) =
      ((((s.powersetCard k ∪ s.powersetCard l).filter
        (fun A => A.sup a ≤ t)).card : ℝ) /
        (s.powersetCard k ∪ s.powersetCard l).card) := by
  rw [basketFraction_eq_union]
  simp only [Finset.sup_le_iff]

/-- Height expression for attaching the two complementary groups of branches. -/
noncomputable def basketHeight {α : Type*} [DecidableEq α]
    (s S : Finset α) (a : α → ℕ) (base high low : ℕ) : ℕ :=
  max base (max (high + S.sup a) (low + (s \ S).sup a))

/-- Above the common lower bound, only branches in the higher basket can
violate the threshold. This also treats empty baskets without exceptions. -/
theorem basketHeight_le_iff {α : Type*} [DecidableEq α]
    (s S : Finset α) (a : α → ℕ) (base high low x : ℕ) (hlow : low ≤ high) :
    basketHeight s S a base high low ≤ x ↔
      base ≤ x ∧ high ≤ x ∧ low + s.sup a ≤ x ∧ ∀ r ∈ S, a r ≤ x - high := by
  constructor
  · intro h
    simp only [basketHeight, max_le_iff] at h
    have hhigh : high ≤ x := by omega
    have hlowx : low ≤ x := by omega
    have hsup : s.sup a ≤ x - low := by
      apply Finset.sup_le
      intro r hr
      by_cases hs : r ∈ S
      · have hh := Finset.le_sup (f := a) hs
        omega
      · have hh := Finset.le_sup (f := a) (Finset.mem_sdiff.mpr ⟨hr, hs⟩)
        omega
    refine ⟨h.1, hhigh, by omega, ?_⟩
    intro r hr
    have hh := Finset.le_sup (f := a) hr
    omega
  · rintro ⟨hbase, hhigh, hlowall, hall⟩
    have hsup : S.sup a ≤ x - high := Finset.sup_le hall
    have hcomp : (s \ S).sup a ≤ s.sup a := by
      apply Finset.sup_le
      intro r hr
      exact Finset.le_sup (Finset.mem_sdiff.mp hr).1
    unfold basketHeight
    omega

/-- The finite height CDF for the union of the two cardinality families. -/
noncomputable def basketHeightFraction {α : Type*} [DecidableEq α]
    (s : Finset α) (k l : ℕ) (a : α → ℕ) (base high low x : ℕ) : ℝ :=
  ((((s.powersetCard k ∪ s.powersetCard l).filter
    (fun S => basketHeight s S a base high low ≤ x)).card : ℝ) /
      (s.powersetCard k ∪ s.powersetCard l).card)

theorem basketHeightFraction_eq {α : Type*} [DecidableEq α]
    (s : Finset α) (k l : ℕ) (a : α → ℕ) (base high low x : ℕ) (hlow : low ≤ high) :
    basketHeightFraction s k l a base high low x =
      if base ≤ x ∧ high ≤ x ∧ low + s.sup a ≤ x then
        basketFraction s k l (fun r => a r ≤ x - high) else 0 := by
  classical
  unfold basketHeightFraction
  by_cases hc : base ≤ x ∧ high ≤ x ∧ low + s.sup a ≤ x
  · rw [ite_eq_left hc, basketFraction_eq_union]
    congr 2
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro S _
    rw [basketHeight_le_iff s S a base high low x hlow]
    exact ⟨fun h => h.2.2.2, fun h => ⟨hc.1, hc.2.1, hc.2.2, h⟩⟩
  · rw [ite_eq_right hc]
    have he : (s.powersetCard k ∪ s.powersetCard l).filter
        (fun S => basketHeight s S a base high low ≤ x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hh := (basketHeight_le_iff s S a base high low x hlow).mp
        (Finset.mem_filter.mp hS).2
      exact hc ⟨hh.1, hh.2.1, hh.2.2.1⟩
    simp [he]

/-- The within-class height comparison in case A, with the larger attachment
depth named first. -/
theorem eggsBasket_height {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α → ℕ) (base high low x : ℕ) (hlow : low ≤ high)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ s.card) (hhalf : s.card - k - 1 ≤ k) :
    basketHeightFraction s k (s.card - k) a base high low x ≤
      basketHeightFraction s l (s.card - l) a base high low x := by
  rw [basketHeightFraction_eq s k (s.card - k) a base high low x hlow,
    basketHeightFraction_eq s l (s.card - l) a base high low x hlow]
  split
  · exact eggsBasket_subsets s _ hkl hl hhalf
  · exact le_rfl

/-- The within-class height comparison in case B on the remaining `N-1`
components, after the forced component has entered the baseline. -/
theorem eggsBasket_height_pred {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α → ℕ) (base high low x : ℕ) (hlow : low ≤ high)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ s.card + 1) (hhalf : s.card + 1 - k - 1 ≤ k) :
    basketHeightFraction s k (s.card + 1 - k) a base high low x ≤
      basketHeightFraction s l (s.card + 1 - l) a base high low x := by
  rw [basketHeightFraction_eq s k (s.card + 1 - k) a base high low x hlow,
    basketHeightFraction_eq s l (s.card + 1 - l) a base high low x hlow]
  split
  · exact eggsBasket_subsets_pred s _ hkl hl hhalf
  · exact le_rfl

theorem complementary_family_mem {α : Type*} [DecidableEq α]
    (s A : Finset α) {k : ℕ} (hk : k ≤ s.card)
    (hA : A ∈ s.powersetCard k ∪ s.powersetCard (s.card - k)) :
    s \ A ∈ s.powersetCard k ∪ s.powersetCard (s.card - k) := by
  rcases Finset.mem_union.mp hA with hA | hA
  · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
    apply Finset.mem_union_right
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hsub, hcard]⟩
  · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
    apply Finset.mem_union_left
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hsub, hcard, Nat.sub_sub_self hk]⟩

theorem complementary_family_subset {α : Type*} [DecidableEq α]
    (s A : Finset α) {k : ℕ}
    (hA : A ∈ s.powersetCard k ∪ s.powersetCard (s.card - k)) : A ⊆ s := by
  exact (Finset.mem_union.mp hA).elim (fun h => (Finset.mem_powersetCard.mp h).1)
    (fun h => (Finset.mem_powersetCard.mp h).1)

/-- Complementing a subset interchanges the two attachment depths. -/
theorem basketHeightFraction_swap {α : Type*} [DecidableEq α]
    (s : Finset α) {k : ℕ} (hk : k ≤ s.card)
    (a : α → ℕ) (base high low x : ℕ) :
    basketHeightFraction s k (s.card - k) a base high low x =
      basketHeightFraction s k (s.card - k) a base low high x := by
  classical
  have hheight (A : Finset α) (hA : A ⊆ s) :
      basketHeight s (s \ A) a base low high = basketHeight s A a base high low := by
    unfold basketHeight
    rw [Finset.sdiff_sdiff_eq_self hA, max_comm (low + (s \ A).sup a)]
  unfold basketHeightFraction
  congr 2
  apply Finset.card_bij (fun A _ => s \ A)
  · intro A hA
    obtain ⟨hAfam, hAheight⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨complementary_family_mem s A hk hAfam,
      by rwa [hheight A (complementary_family_subset s A hAfam)]⟩
  · intro A hA B hB heq
    have hsubA := complementary_family_subset s A (Finset.mem_filter.mp hA).1
    have hsubB := complementary_family_subset s B (Finset.mem_filter.mp hB).1
    have hh := congrArg (fun C => s \ C) heq
    simpa only [Finset.sdiff_sdiff_eq_self hsubA, Finset.sdiff_sdiff_eq_self hsubB] using hh
  · intro B hB
    obtain ⟨hBfam, hBheight⟩ := Finset.mem_filter.mp hB
    have hsubB := complementary_family_subset s B hBfam
    have hcomp := complementary_family_mem s B hk hBfam
    refine ⟨s \ B, Finset.mem_filter.mpr ⟨hcomp, ?_⟩, Finset.sdiff_sdiff_eq_self hsubB⟩
    have hh := hheight (s \ B) Finset.sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hsubB] at hh
    rwa [← hh]

/-- Case A without an ordering assumption on the two attachment depths. -/
theorem eggsBasket_height_unordered {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α → ℕ) (base h₁ h₂ x : ℕ)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ s.card) (hhalf : s.card - k - 1 ≤ k) :
    basketHeightFraction s k (s.card - k) a base h₁ h₂ x ≤
      basketHeightFraction s l (s.card - l) a base h₁ h₂ x := by
  by_cases h : h₂ ≤ h₁
  · exact eggsBasket_height s a base h₁ h₂ x h hkl hl hhalf
  · rw [basketHeightFraction_swap s (by omega : k ≤ s.card) a base h₁ h₂ x,
      basketHeightFraction_swap s hl a base h₁ h₂ x]
    exact eggsBasket_height s a base h₂ h₁ x (by omega) hkl hl hhalf

end CriticalTrees.Probability
