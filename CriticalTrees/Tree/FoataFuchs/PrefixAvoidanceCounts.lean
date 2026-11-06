module

public import CriticalTrees.Tree.FoataFuchs.SamplingLaw

/-! # Nonnegative exact counts for avoiding a marked label in a word prefix -/

@[expose] public section

open scoped BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

noncomputable def avoidPrefixFinset (d : Fin n → ℕ) (a : Fin n) (l : ℕ) : Finset (WordSpace d) :=
  Finset.univ.filter (fun w => ∀ i : Fin (n - 1), i.val < l → w.val i ≠ a)

@[simp] theorem mem_avoidPrefixFinset (d : Fin n → ℕ) (a : Fin n) (l : ℕ) (w : WordSpace d) :
    w ∈ avoidPrefixFinset d a l ↔ ∀ i : Fin (n - 1), i.val < l → w.val i ≠ a := by
  simp [avoidPrefixFinset]

theorem reindexWord_mem_avoidPrefix (d : Fin n → ℕ) (a : Fin n) (l : ℕ)
    (σ : Equiv.Perm (Fin (n - 1)))
    (hfix : ∀ i : Fin (n - 1), i.val < l → σ i = i) (w : WordSpace d) :
    reindexWord d σ w ∈ avoidPrefixFinset d a l ↔ w ∈ avoidPrefixFinset d a l := by
  simp only [mem_avoidPrefixFinset]
  constructor <;> intro h i hi <;>
    simpa only [reindexWord_apply, hfix i hi] using h i hi

theorem card_avoidPrefix_coordinate_eq (d : Fin n → ℕ) (a : Fin n) (l : ℕ)
    (k j : Fin (n - 1)) (hk : l ≤ k.val) (hj : l ≤ j.val) :
    ((avoidPrefixFinset d a l).filter (fun w => w.val k = a)).card =
      ((avoidPrefixFinset d a l).filter (fun w => w.val j = a)).card := by
  let σ := Equiv.swap k j
  have hfix : ∀ i : Fin (n - 1), i.val < l → σ i = i := by
    intro i hi
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> subst i <;> omega
  apply Finset.card_equiv (reindexWord d σ)
  intro w
  simp only [Finset.mem_filter, reindexWord_mem_avoidPrefix d a l σ hfix, reindexWord_apply]
  simp [σ]

theorem card_avoidPrefix_remaining_occurrences (d : Fin n → ℕ) (a : Fin n) (l : ℕ)
    (w : WordSpace d) (hw : w ∈ avoidPrefixFinset d a l) :
    ((remainingPositions n l).filter (fun k => w.val k = a)).card = d a := by
  have havoid := (mem_avoidPrefixFinset d a l w).mp hw
  have hsets : (remainingPositions n l).filter (fun k => w.val k = a) =
      Finset.univ.filter (fun k : Fin (n - 1) => w.val k = a) := by
    ext k
    simp only [remainingPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro hka
      refine ⟨?_, hka⟩
      by_contra hk
      exact havoid k (by omega) hka
  rw [hsets]
  exact w.property a

/-- Double counting all remaining marked copies works also for empty avoidance fibres. -/
theorem avoidPrefix_coordinate_count_balance (d : Fin n → ℕ) (a : Fin n) (l : ℕ)
    (k : Fin (n - 1)) (hk : l ≤ k.val) :
    (n - 1 - l) * ((avoidPrefixFinset d a l).filter (fun w => w.val k = a)).card =
      (avoidPrefixFinset d a l).card * d a := by
  calc
    _ = ∑ j ∈ remainingPositions n l,
        ((avoidPrefixFinset d a l).filter (fun w => w.val j = a)).card := by
      rw [Finset.sum_const_nat
        (m := ((avoidPrefixFinset d a l).filter (fun w => w.val k = a)).card)]
      · rw [card_remainingPositions]
      · intro j hj
        exact card_avoidPrefix_coordinate_eq d a l j k (Finset.mem_filter.mp hj).2 hk
    _ = ∑ w ∈ avoidPrefixFinset d a l,
        ((remainingPositions n l).filter (fun j => w.val j = a)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := Finset.sum_const_nat
      (fun w hw => card_avoidPrefix_remaining_occurrences d a l w hw)

theorem avoidPrefix_card_succ_add_hit (d : Fin n → ℕ) (a : Fin n) (l : ℕ)
    (k : Fin (n - 1)) (hk : k.val = l) :
    (avoidPrefixFinset d a (l + 1)).card +
      ((avoidPrefixFinset d a l).filter (fun w => w.val k = a)).card =
      (avoidPrefixFinset d a l).card := by
  have hsets : (avoidPrefixFinset d a l).filter (fun w => ¬w.val k = a) =
      avoidPrefixFinset d a (l + 1) := by
    ext w
    simp only [Finset.mem_filter, mem_avoidPrefixFinset]
    constructor
    · rintro ⟨hprev, hne⟩ i hi
      by_cases hil : i.val < l
      · exact hprev i hil
      · have hik : i = k := Fin.ext (by omega)
        subst i
        exact hne
    · intro hnext
      exact ⟨fun i hi => hnext i (by omega), hnext k (by omega)⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := avoidPrefixFinset d a l) (p := fun w => w.val k = a)
  rw [hsets] at hsplit
  omega

theorem degree_le_wordLength (d : Fin n → ℕ) (hd : ValidDegree d) (a : Fin n) : d a ≤ n - 1 := by
  have hle : d a ≤ ∑ i : Fin n, d i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ a)
  change (∑ i : Fin n, d i) + 1 = n at hd
  omega

/-- The recurrence only uses nonnegative natural factors, even when too few
unmarked labels remain to realize a history. -/
theorem avoidPrefix_card_recurrence (d : Fin n → ℕ) (hd : ValidDegree d)
    (a : Fin n) (l : ℕ) (hl : l < n - 1) :
    (n - 1) * (avoidPrefixFinset d a (l + 1)).card ≤
      (n - 1 - d a) * (avoidPrefixFinset d a l).card := by
  let k : Fin (n - 1) := ⟨l, hl⟩
  let A := (avoidPrefixFinset d a l).card
  let H := ((avoidPrefixFinset d a l).filter (fun w => w.val k = a)).card
  let B := (avoidPrefixFinset d a (l + 1)).card
  have hbalance : (n - 1 - l) * H = A * d a :=
    avoidPrefix_coordinate_count_balance d a l k (Nat.le_refl l)
  have hpart : B + H = A := avoidPrefix_card_succ_add_hit d a l k rfl
  have hhit : A * d a ≤ (n - 1) * H := by
    rw [← hbalance]
    exact Nat.mul_le_mul_right H (Nat.sub_le _ _)
  have hpartmul := congrArg (fun z : ℕ => (n - 1) * z) hpart
  have hproduct : (n - 1 - d a) * A + A * d a = (n - 1) * A := by
    calc
      _ = (n - 1 - d a + d a) * A := by ring
      _ = _ := by rw [Nat.sub_add_cancel (degree_le_wordLength d hd a)]
  change (n - 1) * B ≤ (n - 1 - d a) * A
  nlinarith only [hhit, hpartmul, hproduct]

end CriticalTrees.FoataFuchs
