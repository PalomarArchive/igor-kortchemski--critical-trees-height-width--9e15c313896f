module

public import CriticalTrees.Probability.FiniteExponentialBounds

/-! # Uniform atom bounds for a compact range of finite tilting parameters -/

@[expose] public section

open scoped BigOperators NNReal

namespace CriticalTrees.Probability

theorem finiteExponentialLaw_atom_lower {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (H L θ : ℝ) (hH : 0 ≤ H) (hx : ∀ i, |x i| ≤ H)
    (hθ : 0 ≤ θ) (hθL : θ ≤ L) (hmass : (∑ i, (w i : ℝ)) ≤ 1)
    (i : α) (a : ℝ) (ha : 0 ≤ a) (haw : a ≤ (w i : ℝ)) :
    a * Real.exp (-2 * (H * L)) ≤ (finiteExponentialLaw w hw x θ i).toReal := by
  have hZ : finiteExpPartition w x θ ≤ Real.exp (H * L) := by
    calc
      _ ≤ (∑ i, (w i : ℝ)) * Real.exp (H * L) :=
        finiteExpPartition_le_sum_mul_exp w x H L θ hH hx hθ hθL
      _ ≤ 1 * Real.exp (H * L) := mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le
      _ = _ := one_mul _
  have hexponent : -(H * L) ≤ θ * x i := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hx i)).1 hθ
    have h2 := mul_le_mul_of_nonneg_right hθL hH
    nlinarith
  have hnum : a * Real.exp (-(H * L)) ≤ (w i : ℝ) * Real.exp (θ * x i) :=
    mul_le_mul haw (Real.exp_le_exp.mpr hexponent) (Real.exp_pos _).le (w i).coe_nonneg
  rw [finiteExponentialLaw_atom]
  calc
    _ = a * Real.exp (-(H * L)) / Real.exp (H * L) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    _ ≤ _ := div_le_div₀ ((mul_nonneg ha (Real.exp_pos _).le).trans hnum) hnum
      (finiteExpPartition_pos w hw x θ) hZ

end CriticalTrees.Probability
