module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Explicit finite thinning weights on an observation fibre -/

@[expose] public section

open scoped BigOperators NNReal Classical

namespace CriticalTrees.Probability

variable {α : Type*}

noncomputable def goodFraction (F : Finset α) (P : α → Prop) : ℝ≥0 :=
  ((F.filter P).card : ℝ≥0) / F.card

noncomputable def thinnedHeadWeight (F : Finset α) (P : α → Prop) (r : ℝ≥0)
    (x : α) : ℝ≥0 := if P x then r / goodFraction F P else 0

theorem thinnedHeadWeight_le_one (F : Finset α) (P : α → Prop) (r : ℝ≥0)
    (hr : r ≤ goodFraction F P) (x : α) : thinnedHeadWeight F P r x ≤ 1 := by
  unfold thinnedHeadWeight
  split_ifs
  · exact div_le_one_of_le₀ hr (by positivity)
  · exact zero_le_one

theorem sum_thinnedHeadWeight (F : Finset α) (P : α → Prop) (r : ℝ≥0)
    (hr : F.Nonempty → r ≤ goodFraction F P) :
    (∑ x ∈ F, thinnedHeadWeight F P r x) = r * F.card := by
  by_cases hF : F.Nonempty
  · have hF0 : (F.card : ℝ≥0) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hF).ne'
    have hbound := hr hF
    by_cases hG : (F.filter P).card = 0
    · have hr0 : r = 0 := by
        apply le_antisymm _ bot_le
        simpa [goodFraction, hG] using hbound
      simp [thinnedHeadWeight, hr0]
    · have hG0 : ((F.filter P).card : ℝ≥0) ≠ 0 := by exact_mod_cast hG
      simp only [thinnedHeadWeight, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, goodFraction]
      field_simp
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [he]

end CriticalTrees.Probability
