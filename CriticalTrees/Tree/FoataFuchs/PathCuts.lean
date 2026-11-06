module

public import CriticalTrees.Tree.FoataFuchs.DecodeTree

/-! # Ordered repeat cuts for Foata--Fuchs paths -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- Repeat positions in source order, converted to zero-based natural indices. -/
def repeatPositions (w : Fin (n - 1) → Fin n) : List ℕ :=
  ((List.finRange (n - 1)).filter (fun j => decide (IsRepeat w j))).map Fin.val

@[simp] theorem mem_repeatPositions (w : Fin (n - 1) → Fin n) (r : ℕ) :
    r ∈ repeatPositions w ↔ ∃ j : Fin (n - 1), IsRepeat w j ∧ j.val = r := by
  simp [repeatPositions, and_comm]

theorem repeatPositions_sorted (w : Fin (n - 1) → Fin n) :
    (repeatPositions w).SortedLT := by
  unfold repeatPositions
  rw [List.sortedLT_iff_pairwise, List.pairwise_map]
  have hsort : ((List.finRange (n - 1)).filter
      (fun j => decide (IsRepeat w j))).SortedLT :=
    ((List.sortedLT_finRange (n - 1)).pairwise.filter _).sortedLT
  simpa using hsort.pairwise

theorem repeatPositions_mem_bounds (w : Fin (n - 1) → Fin n) {r : ℕ}
    (hr : r ∈ repeatPositions w) : 0 < r ∧ r < n - 1 := by
  obtain ⟨j, hj, rfl⟩ := (mem_repeatPositions w _).mp hr
  obtain ⟨i, hij, _⟩ := hj
  have hlt : i.val < j.val := by simpa using hij
  exact ⟨by omega, j.isLt⟩

theorem length_repeatPositions (w : Fin (n - 1) → Fin n) :
    (repeatPositions w).length = repeatCount w := by
  unfold repeatPositions repeatCount
  rw [List.length_map]
  have hset :
      ((List.finRange (n - 1)).filter (fun j => decide (IsRepeat w j))).toFinset =
        Finset.univ.filter (IsRepeat w) := by
    ext j
    simp
  rw [← List.toFinset_card_of_nodup
    ((List.nodup_finRange (n - 1)).filter _), hset]

/-- The rank of a word position among repeat cuts is its inclusive repeat
count, the same index used to select the next leaf. -/
theorem repeatsThrough_eq_repeatPositions_filter_length
    (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) :
    repeatsThrough w k = ((repeatPositions w).filter (· ≤ k.val)).length := by
  classical
  have hset :
      ((repeatPositions w).filter (fun r => r ≤ k.val)).toFinset =
        (Finset.univ.filter
          (fun j : Fin (n - 1) => j.val ≤ k.val ∧ IsRepeat w j)).image Fin.val := by
    ext r
    constructor
    · intro hr
      have hrf := List.mem_filter.mp (List.mem_toFinset.mp hr)
      obtain ⟨j, hjrep, hjval⟩ := (mem_repeatPositions w r).mp hrf.1
      have hrle : r ≤ k.val := of_decide_eq_true hrf.2
      have hjle : j.val ≤ k.val := by rw [hjval]; exact hrle
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hjle, hjrep⟩⟩, hjval⟩
    · intro hr
      rcases Finset.mem_image.mp hr with ⟨j, hjmem, hjval⟩
      rcases (Finset.mem_filter.mp hjmem).2 with ⟨hjle, hjrep⟩
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨(mem_repeatPositions w r).mpr ⟨j, hjrep, hjval⟩, ?_⟩
      exact decide_eq_true (hjval ▸ hjle)
  have hnd : ((repeatPositions w).filter (fun r => r ≤ k.val)).Nodup :=
    (repeatPositions_sorted w).nodup.filter _
  calc
    repeatsThrough w k =
        (Finset.univ.filter
          (fun j : Fin (n - 1) => j.val ≤ k.val ∧ IsRepeat w j)).card := rfl
    _ = ((Finset.univ.filter
          (fun j : Fin (n - 1) => j.val ≤ k.val ∧ IsRepeat w j)).image Fin.val).card := by
            symm
            exact Finset.card_image_of_injective _ Fin.val_injective
    _ = (((repeatPositions w).filter (fun r => r ≤ k.val)).toFinset).card := by
          rw [hset]
    _ = ((repeatPositions w).filter (fun r => r ≤ k.val)).length :=
          List.toFinset_card_of_nodup hnd

private theorem filter_le_eq_takeWhile_of_sorted {l : List ℕ}
    (hs : l.SortedLT) (k : ℕ) : l.filter (· ≤ k) = l.takeWhile (· ≤ k) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.sortedLT_cons] at hs
      rcases hs with ⟨hall, hsort⟩
      by_cases ha : a ≤ k
      · simp only [List.filter_cons, List.takeWhile_cons, ha]
        exact congrArg (List.cons a) (ih hsort)
      · have hnil : l.filter (· ≤ k) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb
          have hab := hall b hb
          simp only [decide_eq_true_eq, not_le]
          omega
        simp [ha, hnil]

private theorem filter_gt_eq_dropWhile_of_sorted {l : List ℕ}
    (hs : l.SortedLT) (k : ℕ) : l.filter (k < ·) = l.dropWhile (· ≤ k) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.sortedLT_cons] at hs
      rcases hs with ⟨hall, hsort⟩
      by_cases ha : a ≤ k
      · have hka : ¬ k < a := by omega
        simpa [ha, hka] using ih hsort
      · have htail : ∀ b ∈ l, k < b := by
          intro b hb
          have hab := hall b hb
          omega
        have hka : k < a := by omega
        have hfilter : l.filter (k < ·) = l := by
          apply List.filter_eq_self.mpr
          intro b hb
          exact decide_eq_true (htail b hb)
        rw [List.filter_cons, List.dropWhile_cons]
        simp [ha, hka, hfilter]

/-- Sorted repeat locations split at a word index into the prefix of repeats
already reached and the suffix of later repeats. -/
theorem repeatPositions_split_at (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) :
    (repeatPositions w).filter (· ≤ k.val) ++
      (repeatPositions w).filter (k.val < ·) = repeatPositions w := by
  rw [filter_le_eq_takeWhile_of_sorted (repeatPositions_sorted w) k.val,
    filter_gt_eq_dropWhile_of_sorted (repeatPositions_sorted w) k.val,
    List.takeWhile_append_dropWhile]

theorem pathCuts_eq_repeatPositions (w : Fin (n - 1) → Fin n) :
    pathCuts w = [0] ++ repeatPositions w ++ [n - 1] := by
  rfl

theorem pathCuts_length (w : Fin (n - 1) → Fin n) :
    (pathCuts w).length = repeatCount w + 2 := by
  rw [pathCuts_eq_repeatPositions, List.length_append, List.length_append,
    length_repeatPositions]
  simp only [List.length_cons, List.length_nil]
  omega

theorem pathCuts_sorted (w : Fin (n - 1) → Fin n) (hn : 2 ≤ n) :
    (pathCuts w).SortedLT := by
  rw [pathCuts_eq_repeatPositions]
  have hsingle : ([0] : List ℕ).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    simp
  have hterminal : ([n - 1] : List ℕ).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    simp
  have hstart : ([0] ++ repeatPositions w).SortedLT := by
    apply List.sortedLT_append.mpr
    refine ⟨hsingle, repeatPositions_sorted w, ?_⟩
    intro a ha b hb
    have ha0 : a = 0 := by simpa using ha
    have hbpos := repeatPositions_mem_bounds w hb
    omega
  apply List.sortedLT_append.mpr
  refine ⟨hstart, hterminal, ?_⟩
  intro a ha b hb
  have hbn : b = n - 1 := by simpa using hb
  have hap : a < n - 1 := by
    rcases List.mem_append.mp ha with ha0 | har
    · have : a = 0 := by simpa using ha0
      subst a
      omega
    · exact (repeatPositions_mem_bounds w har).2
  omega

end CriticalTrees.FoataFuchs

