module

public import CriticalTrees.Tree.FoataFuchs.Decode

/-! # Total attachments for the concrete Foata--Fuchs decoder -/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem repeatsThrough_le (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) :
    repeatsThrough w k ≤ repeatCount w := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.2

theorem length_zeroLabels (d : Fin n → ℕ) :
    Compression.positiveCount d + (Compression.zeroLabels d).length = n := by
  have h := Compression.length_stableLabels d
  simpa only [Compression.stableLabels, List.length_append,
    Compression.length_positiveLabels] using h

theorem repeatsThrough_lt_zeroLabels (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (k : Fin (n - 1)) :
    repeatsThrough w.val k < (Compression.zeroLabels d).length := by
  have hp := (Compression.positiveCount_bounds d hd).2.1
  have hn := (Compression.positiveCount_bounds d hd).1
  have hlen := length_zeroLabels d
  have hr := repeatsThrough_le w.val k
  rw [repeatCount_eq_of_valid d hd w] at hr
  omega

theorem nextLeaf?_total (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (k : Fin (n - 1)) :
    ∃ v : Fin n, nextLeaf? d w.val k = some v := by
  have hlt := repeatsThrough_lt_zeroLabels d hd w k
  exact ⟨(Compression.zeroLabels d)[repeatsThrough w.val k],
    List.getElem?_eq_getElem hlt⟩

/-- Every position has a genuine target, including the final terminal leaf. -/
theorem stepTarget_total (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (k : Fin (n - 1)) :
    ∃ v : Fin n, stepTarget d w.val k = some v := by
  obtain ⟨v, hv⟩ := nextLeaf?_total d hd w k
  unfold stepTarget
  cases h : nextPosition? k with
  | none => exact ⟨v, hv⟩
  | some j =>
    by_cases hj : IsRepeat w.val j
    · exact ⟨v, by simp only [ite_eq_left hj]; exact hv⟩
    · exact ⟨w.val j, by simp only [ite_eq_right hj]⟩

theorem word_degree_ne_zero (d : Fin n → ℕ) (w : WordSpace d)
    (k : Fin (n - 1)) : d (w.val k) ≠ 0 := by
  rw [← w.property (w.val k)]
  exact ne_of_gt (Finset.card_pos.mpr ⟨k, by simp⟩)

theorem nextLeaf?_degree_zero (d : Fin n → ℕ) (w : Fin (n - 1) → Fin n)
    (k : Fin (n - 1)) (v : Fin n) (h : nextLeaf? d w k = some v) : d v = 0 := by
  exact (Compression.mem_zeroLabels d v).mp (List.mem_of_getElem? h)

/-- The two disjoint kinds of actual attachment target. -/
theorem stepTarget_cases (d : Fin n → ℕ) (w : Fin (n - 1) → Fin n)
    (k : Fin (n - 1)) (v : Fin n) (h : stepTarget d w k = some v) :
    (∃ j : Fin (n - 1), j.val = k.val + 1 ∧ ¬ IsRepeat w j ∧ w j = v) ∨
      (¬ NextIsNew w k ∧ nextLeaf? d w k = some v) := by
  unfold stepTarget at h
  cases hn : nextPosition? k with
  | none =>
    right
    exact ⟨by simp only [NextIsNew, hn, not_false_eq_true], by simpa only [hn] using h⟩
  | some j =>
    have hval : j.val = k.val + 1 := by
      unfold nextPosition? at hn
      split_ifs at hn with hnext
      · exact congrArg Fin.val (Option.some.inj hn.symm)
    by_cases hj : IsRepeat w j
    · right
      refine ⟨by simpa only [NextIsNew, hn, not_not] using hj, ?_⟩
      simpa only [hn, ite_eq_left hj] using h
    · left
      refine ⟨j, hval, hj, ?_⟩
      exact Option.some.inj (by simpa only [hn, ite_eq_right hj] using h)

theorem firstOccurrence_injective (w : Fin (n - 1) → Fin n)
    (j l : Fin (n - 1)) (hj : ¬ IsRepeat w j) (hl : ¬ IsRepeat w l)
    (h : w j = w l) : j = l := by
  rcases lt_trichotomy j l with hjl | heq | hlj
  · exact False.elim (hl ⟨j, hjl, h⟩)
  · exact heq
  · exact False.elim (hj ⟨l, hlj, h.symm⟩)

/-- Between two distinct cut positions at least one new global repeat is counted. -/
theorem repeatsThrough_lt_of_cut (w : Fin (n - 1) → Fin n)
    (k l : Fin (n - 1)) (hkl : k < l) (hk : ¬ NextIsNew w k) :
    repeatsThrough w k < repeatsThrough w l := by
  have hnext : k.val + 1 < n - 1 := by omega
  let j : Fin (n - 1) := ⟨k.val + 1, hnext⟩
  have hj : IsRepeat w j := by
    simpa only [NextIsNew, nextPosition?, dite_eq_left hnext, not_not] using hk
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · intro heq
    have hjl : j ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val ≤ l.val ∧ IsRepeat w i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by dsimp [j]; omega, hj⟩
    rw [← heq] at hjl
    have hbad := (Finset.mem_filter.mp hjl).2.1
    dsimp [j] at hbad
    omega

end CriticalTrees.FoataFuchs
