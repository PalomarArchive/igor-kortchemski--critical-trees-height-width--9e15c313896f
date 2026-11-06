module

public import CriticalTrees.Cauchy.LocalBridgeBlock
import Mathlib.Tactic

/-! # The power-eight block estimate of blueprint Lemma 4 -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- Blueprint (11), uniformly in the block length. The lower restriction is
`n ≤ 3m`, and the upper restriction is weakened to `m ≤ n`. -/
theorem no_large_block_bound (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ 3 * m → m ≤ n →
      ((Measure.pi fun _ : Fin m => μ.toMeasure)
        {ω | -1 ≤ ∑ i, ((ω i : ℝ) - 1) ∧
          ∀ i, (ω i : ℝ) - 1 ≤ centering μ a n / 64}).toReal ≤
        Real.exp 512 * ((n : ℝ) * L (centering μ a n) / centering μ a n) ^ 8 := by
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hyt : Tendsto (fun n => centering μ a n / 64) atTop atTop :=
    hbt.atTop_div_const (by norm_num)
  have hDratio := upperTailMean_centering_ratio μ hμ ha (by norm_num : (0 : ℝ) < 1 / 64)
  have hDlo := hDratio.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  have hLratio : Tendsto (fun n => L (centering μ a n / 64) / L (centering μ a n))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using
      (hL (1 / 64) (by norm_num)).comp hbt
  have hLhi := hLratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hrhi := (centering_witness_ratio_tendsto_zero μ hμ L hmeas hpos hL hmass ha).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hbt.eventually_ge_atTop 8, hbt.eventually hpos,
    hyt.eventually (truncatedSecondMoment_le μ L hmeas hpos hL hmass),
    hDlo, hLhi, hrhi, eventually_gt_atTop (0 : ℕ)] with n hbn hLb hvn hDn hLn hrn hn
  intro m hnm hmn
  let b := centering μ a n
  let y := b / 64
  let r := (n : ℝ) * L b / b
  let D := ∫ k : ℕ, (if y < (k : ℝ) - 1 then (k : ℝ) - 1 else 0) ∂μ.toMeasure
  let v := ∫ k : ℕ, (if (k : ℝ) - 1 ≤ y then ((k : ℝ) - 1) ^ 2 else 0) ∂μ.toMeasure
  have hb : 8 ≤ b := hbn
  have hb0 : 0 < b := by linarith
  have hy : 0 < y := by dsimp [y]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := hrn
  have hD0 : 0 ≤ D := by
    apply integral_nonneg
    intro k
    change 0 ≤ (if y < (k : ℝ) - 1 then (k : ℝ) - 1 else 0)
    split_ifs with hk
    · linarith
    · rfl
  have hv0 : 0 ≤ v := by
    apply integral_nonneg
    intro k
    change 0 ≤ (if (k : ℝ) - 1 ≤ y then ((k : ℝ) - 1) ^ 2 else 0)
    split_ifs <;> positivity
  have hDlarge : (3 / 4 : ℝ) * b ≤ (n : ℝ) * D := by
    change 3 / 4 < (n : ℝ) *
      (∫ k : ℕ, (if (1 / 64 : ℝ) * b < (k : ℝ) - 1 then (k : ℝ) - 1 else 0)
        ∂μ.toMeasure) / b at hDn
    have heq : (1 / 64 : ℝ) * b = y := by dsimp [y]; ring
    rw [heq] at hDn
    exact ((lt_div_iff₀ hb0).mp hDn).le
  have hmd : b / 4 ≤ (m : ℝ) * D := by
    have hnmR : (n : ℝ) ≤ 3 * m := by exact_mod_cast hnm
    have := mul_le_mul_of_nonneg_right hnmR hD0
    linarith
  have hLv : L y ≤ 2 * L b := by
    exact ((div_lt_iff₀ hLb).mp hLn).le
  have hvlarge : v ≤ 8 * y * L b := by
    have hv : v ≤ 4 * y * L y := hvn
    have := mul_le_mul_of_nonneg_left hLv (by positivity : 0 ≤ 4 * y)
    nlinarith
  have hmv : (m : ℝ) * v / (b / 64) ^ 2 ≤ 512 * r := by
    apply (div_le_iff₀ (sq_pos_of_pos (show 0 < b / 64 from hy))).mpr
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h1 := mul_le_mul_of_nonneg_right hmnR hv0
    have h2 := mul_le_mul_of_nonneg_left hvlarge hn0.le
    have heq : 512 * r * (b / 64) ^ 2 = (n : ℝ) * (8 * y * L b) := by
      dsimp [r, y]
      field_simp
      ring
    rw [heq]
    exact h1.trans h2
  have hchernoff := truncated_walk_chernoff μ hμ.1 hy
    (show 0 ≤ Real.log (1 / r) / y from div_nonneg
      (Real.log_nonneg ((one_le_div hr).mpr hr1.le)) hy.le) m
  exact hchernoff.trans (block_chernoff_exponent_le hb hr hr1 hmd hmv)

end CriticalTrees.Cauchy
