module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic

/-! # A real height threshold and its exponential ceiling estimate -/

@[expose] public section

namespace CriticalTrees.Optimality

theorem heightCeil_parameters (n : ℕ) (hn : 2 ≤ n) (g D : ℝ)
    (hg : 0 < g) (hD : (n : ℝ) / g < D) :
    let L := Nat.ceil (3 * (n : ℝ) * Real.log (n : ℝ) / D)
    (2 * (L : ℝ) + 1 < 6 * g * Real.log (n : ℝ) + 3) ∧
      ((n : ℝ) ^ 2 * Real.exp (-D * (L : ℝ) / ((n : ℝ) - 1)) ≤ 1 / (n : ℝ)) := by
  let x : ℝ := 3 * (n : ℝ) * Real.log (n : ℝ) / D
  let L : ℕ := Nat.ceil x
  change (2 * (L : ℝ) + 1 < 6 * g * Real.log (n : ℝ) + 3) ∧
    ((n : ℝ) ^ 2 * Real.exp (-D * (L : ℝ) / ((n : ℝ) - 1)) ≤ 1 / (n : ℝ))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hden : 0 < (n : ℝ) - 1 := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hDpos : 0 < D := (div_pos hnpos hg).trans hD
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hLupper : (L : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hLlower : x ≤ (L : ℝ) := Nat.le_ceil x
  have hnD : (n : ℝ) / D < g := by
    apply (div_lt_iff₀ hDpos).mpr
    nlinarith only [(div_lt_iff₀ hg).mp hD]
  have hxupper : x < 3 * g * Real.log (n : ℝ) := by
    calc
      _ = (3 * Real.log (n : ℝ)) * ((n : ℝ) / D) := by dsimp [x]; ring
      _ < (3 * Real.log (n : ℝ)) * g := mul_lt_mul_of_pos_left hnD (by positivity)
      _ = _ := by ring
  constructor
  · nlinarith only [hLupper, hxupper]
  · have hquot : 3 * (n : ℝ) * Real.log (n : ℝ) / D ≤ (L : ℝ) := hLlower
    have hDL : 3 * (n : ℝ) * Real.log (n : ℝ) ≤ D * (L : ℝ) := by
      nlinarith only [(div_le_iff₀ hDpos).mp hquot]
    have hrate : 3 * Real.log (n : ℝ) ≤ D * (L : ℝ) / ((n : ℝ) - 1) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith only [hDL, hlog]
    have hexp : Real.exp (-D * (L : ℝ) / ((n : ℝ) - 1)) ≤
        Real.exp (-3 * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ = -(D * (L : ℝ) / ((n : ℝ) - 1)) := by ring
        _ ≤ -(3 * Real.log (n : ℝ)) := neg_le_neg hrate
        _ = _ := by ring
    have hthree : Real.exp ((3 : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ 3 := by
      simpa only [Real.exp_log hnpos, Nat.cast_ofNat] using Real.exp_nat_mul (Real.log (n : ℝ)) 3
    have heq : Real.exp (-3 * Real.log (n : ℝ)) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [show -3 * Real.log (n : ℝ) = -((3 : ℝ) * Real.log (n : ℝ)) by ring,
        Real.exp_neg, hthree]
    calc
      _ ≤ (n : ℝ) ^ 2 * Real.exp (-3 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = _ := by
        rw [heq]
        field_simp [ne_of_gt hnpos]

end CriticalTrees.Optimality
