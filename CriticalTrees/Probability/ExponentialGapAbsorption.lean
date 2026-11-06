module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Absorbing the small- and large-gap prefactors in exponential rates -/

@[expose] public section

namespace CriticalTrees.Probability

theorem exponential_gap_base_mem_Ioo {a : ℝ} (ha : 0 < a) :
    Real.exp (-a / 4) ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

theorem small_gap_exponential_absorption {a η d : ℝ} (ha : 0 < a)
    (hd : 1 ≤ d) (hη : 1 + η ≤ Real.exp (a / 2)) :
    (1 + η) * Real.exp (-a * d) ≤ (Real.exp (-a / 4)) ^ d := by
  rw [← Real.exp_mul]
  have had : a ≤ a * d := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd ha.le
  calc
    _ ≤ Real.exp (a / 2) * Real.exp (-a * d) :=
      mul_le_mul_of_nonneg_right hη (Real.exp_pos _).le
    _ = Real.exp (a / 2 + -a * d) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem exists_large_gap_exponential_absorption {a : ℝ} (ha : 0 < a)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ d : ℝ, D ≤ d →
      C * Real.exp (-a * d / 2) ≤ (Real.exp (-a / 4)) ^ d := by
  let D : ℝ := 4 * C / a + 1
  have hD : 1 ≤ D := by
    have hnonneg : 0 ≤ 4 * C / a := div_nonneg (by positivity) ha.le
    dsimp [D]
    linarith
  refine ⟨D, hD, ?_⟩
  intro d hd
  have hdiv : 4 * C / a ≤ d := by dsimp [D] at hd; linarith
  have hprod : 4 * C ≤ d * a := (div_le_iff₀ ha).mp hdiv
  have hexp : C ≤ Real.exp (a * d / 4) := by
    have hlin : C ≤ a * d / 4 := by nlinarith
    linarith [Real.add_one_le_exp (a * d / 4)]
  rw [← Real.exp_mul]
  calc
    _ ≤ Real.exp (a * d / 4) * Real.exp (-a * d / 2) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = Real.exp (a * d / 4 + -a * d / 2) := (Real.exp_add _ _).symm
    _ = _ := by congr 1; ring

end CriticalTrees.Probability
