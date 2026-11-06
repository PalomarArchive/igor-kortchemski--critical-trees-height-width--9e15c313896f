module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-! # Unit-interval power deficits and a uniform inverse-square bound -/

@[expose] public section

namespace CriticalTrees.Probability

theorem bernoulli_deficit_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxone : x ≤ 1) :
    0 ≤ 1 - (1 - x) ^ k ∧ 1 - (1 - x) ^ k ≤ 1 := by
  have hbase : 0 ≤ 1 - x := sub_nonneg.mpr hxone
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hbase (by linarith)),
    by linarith [pow_nonneg hbase k]⟩

/-- The power deficit divided by its argument decreases on the positive unit
interval, written without division so both zero endpoints are retained. -/
theorem bernoulli_deficit_cross_le (k : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x * (1 - (1 - y) ^ k) ≤ y * (1 - (1 - x) ^ k) := by
  have hyzero : 0 ≤ y := hx.trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
      have hp : (1 - y) ^ k ≤ (1 - x) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg hx hyzero)
      simp only [pow_succ]
      nlinarith only [ih, hmul]

theorem one_sub_inv_sq_le_linear {b z : ℝ} (hb : b < 1) (hz : 0 ≤ z) (hzb : z ≤ b) :
    1 / (1 - z) ^ 2 ≤ 1 + (2 / (1 - b) ^ 2) * z := by
  have hbpos : 0 < 1 - b := by linarith
  have hzpos : 0 < 1 - z := by linarith
  have hden : (1 - b) ^ 2 ≤ (1 - z) ^ 2 :=
    pow_le_pow_left₀ hbpos.le (by linarith) 2
  have hid : 1 / (1 - z) ^ 2 = 1 + (2 * z - z ^ 2) / (1 - z) ^ 2 := by
    field_simp [ne_of_gt hzpos]
    ring
  calc
    _ = 1 + (2 * z - z ^ 2) / (1 - z) ^ 2 := hid
    _ ≤ 1 + (2 * z) / (1 - z) ^ 2 := by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg z]) (sq_nonneg _)
    _ ≤ 1 + (2 * z) / (1 - b) ^ 2 := by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hbpos 2) hden
    _ = _ := by ring

theorem exists_one_sub_inv_sq_linear_bound {b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ b →
      1 / (1 - z) ^ 2 ≤ 1 + C * z := by
  have hbpos : 0 < 1 - b := sub_pos.mpr hb
  refine ⟨2 / (1 - b) ^ 2, div_pos (by norm_num) (pow_pos hbpos 2), ?_⟩
  intro z hz hzb
  exact one_sub_inv_sq_le_linear hb hz hzb

end CriticalTrees.Probability
