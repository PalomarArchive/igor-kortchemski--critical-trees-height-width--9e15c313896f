module

public import CriticalTrees.Walk.Vervaat

/-!
# Endpoint-inclusive first minimum

The source minimizes prefix sums over the full range `0,...,n`. The cycle lemma
uses `0,...,n-1`. When the cyclic minimum is at zero, the source minimum is the
terminal index `n`, where the bridge is `-1`; otherwise the two indices agree.
The proofs below establish the global-minimum and earliest-time properties,
then show that rotating after that source index gives the same excursion.
-/

@[expose] public section

namespace CriticalTrees

/-- Earliest minimum on the endpoint-inclusive index range used in the paper. -/
noncomputable def sourceMinIndex {n : ℕ} (x : bridgeWords n) : ℕ :=
  if (vervaatIndex x).val = 0 then n else (vervaatIndex x).val

theorem sourceMinIndex_le {n : ℕ} (x : bridgeWords n) : sourceMinIndex x ≤ n := by
  unfold sourceMinIndex
  split_ifs
  · exact le_rfl
  · exact Nat.le_of_lt (vervaatIndex x).isLt

theorem sourceMinIndex_pos {n : ℕ} (x : bridgeWords n) : 0 < sourceMinIndex x := by
  have hi := (vervaatIndex x).isLt
  unfold sourceMinIndex
  split_ifs with h
  · omega
  · exact Nat.pos_of_ne_zero h

private theorem sum_take_bridge_endpoint {n : ℕ} (x : bridgeWords n) :
    (x.val.take n).sum = -1 := by
  have ht : x.val.take n = x.val := List.take_of_length_le (le_of_eq x.property.1)
  rw [ht]
  exact x.property.2.2

/-- Prefixes strictly before the source index are strictly higher; prefixes
at or after it are no lower, including the terminal value. -/
theorem sourceMinIndex_firstMin {n : ℕ} (x : bridgeWords n) :
    (∀ j < sourceMinIndex x,
      (x.val.take (sourceMinIndex x)).sum + 1 ≤ (x.val.take j).sum) ∧
    (∀ j, sourceMinIndex x ≤ j → j ≤ n →
      (x.val.take (sourceMinIndex x)).sum ≤ (x.val.take j).sum) := by
  have hcyclic := vervaatIndex_firstMin x
  by_cases hzero : (vervaatIndex x).val = 0
  · have hm : sourceMinIndex x = n := by simp only [sourceMinIndex, ite_eq_left hzero]
    rw [hm]
    constructor
    · intro j hj
      have hp := hcyclic.2 j (by omega) hj
      rw [hzero] at hp
      simp only [List.take_zero, List.sum_nil] at hp
      rw [sum_take_bridge_endpoint]
      omega
    · intro j hj hjn
      have heq : j = n := by omega
      subst j
      exact le_rfl
  · have hm : sourceMinIndex x = (vervaatIndex x).val := by
      simp only [sourceMinIndex, ite_eq_right hzero]
    rw [hm]
    constructor
    · exact hcyclic.1
    · intro j hij hjn
      by_cases hterminal : j = n
      · subst j
        have hpos : 0 < (vervaatIndex x).val := Nat.pos_of_ne_zero hzero
        have hp := hcyclic.1 0 hpos
        simp only [List.take_zero, List.sum_nil] at hp
        rw [sum_take_bridge_endpoint]
        omega
      · exact hcyclic.2 j hij (by omega)

/-- The source index is exactly the earliest global minimizer among all `n+1`
prefix values. This proves the meaning of the index independently of rotation. -/
theorem sourceMinIndex_isLeast {n : ℕ} (x : bridgeWords n) :
    IsLeast {j : ℕ | j ≤ n ∧ ∀ k ≤ n, (x.val.take j).sum ≤ (x.val.take k).sum}
      (sourceMinIndex x) := by
  have hm := sourceMinIndex_le x
  have hmin := sourceMinIndex_firstMin x
  constructor
  · refine ⟨hm, ?_⟩
    intro k hk
    by_cases hkm : k < sourceMinIndex x
    · have h := hmin.1 k hkm
      omega
    · exact hmin.2 k (by omega) hk
  · intro j hj
    have hp := hj.2 (sourceMinIndex x) hm
    by_contra h
    have hstrict := hmin.1 j (by omega)
    omega

/-- The two indexing conventions represent the same cyclic position. -/
theorem sourceMinIndex_mod {n : ℕ} (x : bridgeWords n) :
    sourceMinIndex x % n = (vervaatIndex x).val := by
  by_cases hzero : (vervaatIndex x).val = 0
  · rw [sourceMinIndex, ite_eq_left hzero, Nat.mod_self, hzero]
  · rw [sourceMinIndex, ite_eq_right hzero, Nat.mod_eq_of_lt (vervaatIndex x).isLt]

/-- Rotation starts with the increment after the source minimum, with cyclic wrap.
This is the precise endpoint-inclusive correction of the printed increment index. -/
theorem rotate_sourceMinIndex_eq_vervaatWord {n : ℕ} (x : bridgeWords n) :
    x.val.rotate (sourceMinIndex x) = vervaatWord x := by
  rw [← List.rotate_mod x.val (sourceMinIndex x), x.property.1, sourceMinIndex_mod]
  rfl

theorem isTreeExcursion_rotate_sourceMinIndex {n : ℕ} (x : bridgeWords n) :
    IsTreeExcursion (x.val.rotate (sourceMinIndex x)) := by
  rw [rotate_sourceMinIndex_eq_vervaatWord]
  exact isTreeExcursion_vervaatWord x

end CriticalTrees
