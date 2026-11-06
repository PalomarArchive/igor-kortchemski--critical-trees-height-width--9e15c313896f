module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A unit-interval point avoiding two translated bad sets

Lebesgue translation invariance and the union bound suffice. No convergence,
slow-variation or independence premise is involved.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Probability

/-- Two bad sets whose total volume is less than one cannot cover the unit
interval, even after translating the first set. Outer-measure properties mean
that no measurability assumptions on the sets are necessary. -/
theorem exists_translated_point_avoiding (A B : Set ℝ) (u : ℝ)
    (hsmall : volume A + volume B < 1) :
    ∃ v ∈ Set.Icc (0 : ℝ) 1, u + v ∉ A ∧ v ∉ B := by
  classical
  by_contra hnone
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ (fun v : ℝ => u + v) ⁻¹' A ∪ B := by
    intro v hv
    by_cases hA : u + v ∈ A
    · exact Or.inl hA
    · apply Or.inr
      by_contra hB
      exact hnone ⟨v, hv, hA, hB⟩
  have hle : 1 ≤ volume A + volume B := by
    calc
      1 = volume (Set.Icc (0 : ℝ) 1) := by simp
      _ ≤ volume ((fun v : ℝ => u + v) ⁻¹' A ∪ B) := measure_mono hcover
      _ ≤ volume ((fun v : ℝ => u + v) ⁻¹' A) + volume B := measure_union_le _ _
      _ = volume A + volume B := by rw [measure_preimage_add]
  exact (not_le_of_gt hsmall) hle

/-- A shift in `[-1,1]` sends the unit interval into `[-1,2]`. Small bad-volume
bounds therefore supply a common good point for the two actual functions.
Neither function measurability nor positivity of the threshold is needed for
this purely measure-bound implication. -/
theorem exists_translated_good_point {f g : ℝ → ℝ} {u ε : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hf : volume {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 2 ∧ ε ≤ |f x|} < (1 / 4 : ℝ≥0∞))
    (hg : volume {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ ε ≤ |g x|} < (1 / 4 : ℝ≥0∞)) :
    ∃ v ∈ Set.Icc (0 : ℝ) 1, |f (u + v)| < ε ∧ |g v| < ε := by
  let A : Set ℝ := {x | x ∈ Set.Icc (-1 : ℝ) 2 ∧ ε ≤ |f x|}
  let B : Set ℝ := {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ ε ≤ |g x|}
  have hsmall : volume A + volume B < 1 := by
    calc
      _ < (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) := ENNReal.add_lt_add hf hg
      _ < 1 := by
        apply (ENNReal.toReal_lt_toReal (by simp) (by simp)).mp
        norm_num [ENNReal.toReal_add]
  obtain ⟨v, hv, hA, hB⟩ := exists_translated_point_avoiding A B u hsmall
  have hshift : u + v ∈ Set.Icc (-1 : ℝ) 2 := by
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  refine ⟨v, hv, ?_, ?_⟩
  · exact lt_of_not_ge fun hbad => hA ⟨hshift, hbad⟩
  · exact lt_of_not_ge fun hbad => hB ⟨hv, hbad⟩

end CriticalTrees.Probability
