module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Lebesgue integrals of natural-floor step functions

Every unit interval has volume one. Nonnegative integration therefore gives
these identities without a summability or finiteness assumption.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Probability

/-- Natural-floor step integration is exactly counting on the nonnegative
half-line, including a possibly infinite integral and series. -/
theorem lintegral_nat_floor (f : ℕ → ℝ≥0∞) :
    (∫⁻ x in Set.Ici (0 : ℝ), f (Nat.floor x) ∂volume) = ∑' n : ℕ, f n := by
  have hpartition : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨Nat.floor x, Nat.floor_le hx, Nat.lt_floor_add_one x⟩
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact (Nat.cast_nonneg n).trans hn.1
  have hd : Pairwise (fun i j : ℕ => Disjoint
      (Set.Ico (i : ℝ) ((i : ℝ) + 1)) (Set.Ico (j : ℝ) ((j : ℝ) + 1))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij ((Nat.floor_eq_on_Ico i x hxi).symm.trans (Nat.floor_eq_on_Ico j x hxj))
  rw [hpartition, lintegral_iUnion (fun _ => measurableSet_Ico) hd]
  apply tsum_congr
  intro n
  calc
    (∫⁻ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), f (Nat.floor x) ∂volume) =
        ∫⁻ _ in Set.Ico (n : ℝ) ((n : ℝ) + 1), f n ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ico
      intro x hx
      exact congrArg f (Nat.floor_eq_on_Ico n x hx)
    _ = f n := by simp

/-- An integer cutoff gives the corresponding actual tail series. -/
theorem lintegral_nat_floor_tail (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x in Set.Ici (n : ℝ), f (Nat.floor x) ∂volume) =
      ∑' k : ℕ, if n ≤ k then f k else 0 := by
  classical
  have hsub : Set.Ici (n : ℝ) ⊆ Set.Ici (0 : ℝ) := fun x hx =>
    (Nat.cast_nonneg n).trans hx
  have hindicator :
      (∫⁻ x in Set.Ici (0 : ℝ),
        (Set.Ici (n : ℝ)).indicator (fun x => f (Nat.floor x)) x ∂volume) =
          ∫⁻ x in Set.Ici (n : ℝ), f (Nat.floor x) ∂volume := by
    rw [setLIntegral_indicator measurableSet_Ici, Set.inter_eq_left.mpr hsub]
  calc
    (∫⁻ x in Set.Ici (n : ℝ), f (Nat.floor x) ∂volume) =
        ∫⁻ x in Set.Ici (0 : ℝ),
          (Set.Ici (n : ℝ)).indicator (fun x => f (Nat.floor x)) x ∂volume := hindicator.symm
    _ = ∫⁻ x in Set.Ici (0 : ℝ),
        (if n ≤ Nat.floor x then f (Nat.floor x) else 0) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro x hx
      have hiff : n ≤ Nat.floor x ↔ (n : ℝ) ≤ x := Nat.le_floor_iff hx
      simp only [Set.indicator, Set.mem_Ici, hiff]
    _ = ∑' k : ℕ, if n ≤ k then f k else 0 :=
      lintegral_nat_floor (fun k => if n ≤ k then f k else 0)

end CriticalTrees.Probability
