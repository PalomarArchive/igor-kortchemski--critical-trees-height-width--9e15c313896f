module

public import CriticalTrees.Tree.CycleLemma

/-!
# The cyclic first-minimum transform

The cycle lemma constructs a unique good rotation of a skip-free bridge.
Its index is characterized as the first prefix minimum on the cyclic index
range [0,n). This avoids the printed ambiguous one-based increment offset.
The endpoint-inclusive convention and probabilistic pushforward are separate
lemmas to establish before completing `prop:GWRW`.
-/

@[expose] public section
open scoped ENNReal
namespace CriticalTrees

/-- The unique index in the cyclic range whose rotation is an excursion. -/
noncomputable def vervaatIndex {n : ℕ} (x : bridgeWords n) : Fin n :=
  ⟨Classical.choose (exists_unique_rotate_isTreeExcursion x.property).exists,
    (Classical.choose_spec (exists_unique_rotate_isTreeExcursion x.property).exists).1⟩

/-- The well-defined cyclic bridge-to-excursion transformation. -/
noncomputable def vervaatWord {n : ℕ} (x : bridgeWords n) : List ℤ :=
  x.val.rotate (vervaatIndex x)

theorem isTreeExcursion_vervaatWord {n : ℕ} (x : bridgeWords n) :
    IsTreeExcursion (vervaatWord x) :=
  (Classical.choose_spec (exists_unique_rotate_isTreeExcursion x.property).exists).2

@[simp] theorem length_vervaatWord {n : ℕ} (x : bridgeWords n) :
    (vervaatWord x).length = n := by
  simpa [vervaatWord] using x.property.1

/-- The chosen index is the first minimum of the bridge's cyclic prefix sums. -/
theorem vervaatIndex_firstMin {n : ℕ} (x : bridgeWords n) :
    (∀ j < (vervaatIndex x).val,
      (x.val.take (vervaatIndex x)).sum + 1 ≤ (x.val.take j).sum) ∧
    (∀ j, (vervaatIndex x).val ≤ j → j < n →
      (x.val.take (vervaatIndex x)).sum ≤ (x.val.take j).sum) := by
  apply (isTreeExcursion_rotate_iff x.property (vervaatIndex x).isLt).mp
  exact isTreeExcursion_vervaatWord x

/-- Vervaat rotation preserves the entire multiset of increments. -/
theorem multiset_vervaatWord {n : ℕ} (x : bridgeWords n) :
    (vervaatWord x : Multiset ℤ) = (x.val : Multiset ℤ) :=
  Multiset.coe_eq_coe.mpr (List.rotate_perm _ _)

theorem walkWeight_vervaatWord {n : ℕ} (x : bridgeWords n) (p : ℕ → ℝ≥0∞) :
    walkWeight p (vervaatWord x) = walkWeight p x.val :=
  walkWeight_rotate p x.val (vervaatIndex x)

end CriticalTrees
