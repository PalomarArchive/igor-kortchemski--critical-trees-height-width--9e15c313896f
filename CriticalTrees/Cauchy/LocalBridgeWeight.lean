module

public import CriticalTrees.Cauchy.LocalBridgeCounting
public import CriticalTrees.Cauchy.LocalBridgeTypical
public import CriticalTrees.Cauchy.LocalBridgeUniform
public import CriticalTrees.Cauchy.LocalBridgePotter
import Mathlib.Tactic

/-! # Bounds for the conditional completion weight -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

theorem completionStep_add_one (n : ℕ) (ω : Fin (n - 1) → ℕ) :
    completionStep n ω + 1 = ((n - 1 : ℕ) : ℤ) - ∑ i, (ω i : ℤ) := by
  simp [completionStep, walkSum, Fin.is_lt, Finset.sum_sub_distrib]
  ring

theorem completion_count_cast (n : ℕ) (ω : Fin (n - 1) → ℕ)
    (h : 0 ≤ completionStep n ω) :
    ∑ i, ω i ≤ n - 1 ∧ 1 ≤ n - 1 - ∑ i, ω i ∧
      (((n - 1 - ∑ i, ω i : ℕ) - 1 : ℕ) : ℝ) = (completionStep n ω : ℝ) := by
  have he := completionStep_add_one n ω
  have hsum : (∑ i, (ω i : ℤ)) = ((∑ i, ω i : ℕ) : ℤ) := by push_cast; rfl
  rw [hsum] at he
  have hs : ∑ i, ω i ≤ n - 1 := by omega
  have hq : 1 ≤ n - 1 - ∑ i, ω i := by omega
  refine ⟨hs, hq, ?_⟩
  have hint : (((n - 1 - ∑ i, ω i : ℕ) - 1 : ℕ) : ℤ) = completionStep n ω := by omega
  exact_mod_cast hint

theorem bridgeCompletionWeight_nonneg (μ : PMF ℕ) (m : ℕ) (y : ℝ) (ω : Fin m → ℕ) :
    0 ≤ bridgeCompletionWeight μ m y ω := by
  unfold bridgeCompletionWeight
  split_ifs <;> positivity

/-- Uniform domination of the normalized completion density. -/
theorem completion_weight_bounded (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ω : Fin (n - 1) → ℕ,
      bridgeCompletionWeight μ (n - 1) (centering μ a n / 64) ω /
        (μ (⌈centering μ a n⌉₊ + 1)).toReal ≤ C := by
  obtain ⟨C, hC, hbound⟩ := step_mass_ratio_bounded μ hμ (by norm_num : (0 : ℝ) < 1 / 64)
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbt.eventually hbound, hbt.eventually_gt_atTop 0] with n hn hbn
  intro ω
  unfold bridgeCompletionWeight
  split_ifs with hω
  · have hq : 1 ≤ n - 1 - ∑ i, ω i := by
      by_contra h
      have hz : n - 1 - ∑ i, ω i = 0 := by omega
      have hh := hω.2
      rw [hz] at hh
      norm_num at hh
      linarith
    have hcast : (((n - 1 - ∑ i, ω i : ℕ) - 1 : ℕ) : ℝ) =
        ((n - 1 - ∑ i, ω i : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
    have hh := hn ((n - 1 - ∑ i, ω i) - 1) (by
      rw [hcast]
      simpa only [one_div, mul_comm, div_eq_mul_inv, one_mul] using hω.2)
    simpa only [Nat.sub_add_cancel hq] using hh
  · simpa only [zero_div] using hC.le

/-- On a typical retained sample the completion density is uniformly close to
one. The error modulus `16η` tends to zero as the band shrinks. -/
theorem completion_weight_uniform (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {η ε : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ω : Fin (n - 1) → ℕ,
      |(completionStep n ω : ℝ) / centering μ a n - 1| ≤ η →
      |bridgeCompletionWeight μ (n - 1) (centering μ a n / 64) ω /
        (μ (⌈centering μ a n⌉₊ + 1)).toReal - 1| ≤ 16 * η + ε := by
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  filter_upwards [hbt.eventually (step_mass_ratio_uniform μ hμ hη hηhalf hε),
    hbt.eventually_gt_atTop 0] with n hn hbn
  intro ω hω
  have hlo : (1 / 2 : ℝ) ≤ (completionStep n ω : ℝ) / centering μ a n := by
    have := (abs_le.mp hω).1
    linarith
  have hKpos : 0 < (completionStep n ω : ℝ) := by
    have := (le_div_iff₀ hbn).mp hlo
    nlinarith
  have hK : 0 ≤ completionStep n ω := by exact_mod_cast hKpos.le
  obtain ⟨hs, hq, hcast⟩ := completion_count_cast n ω hK
  have hcut : centering μ a n / 64 < ((n - 1 - ∑ i, ω i : ℕ) : ℝ) - 1 := by
    have hcast' := hcast
    rw [Nat.cast_sub hq, Nat.cast_one] at hcast'
    rw [hcast']
    have := (le_div_iff₀ hbn).mp hlo
    linarith
  rw [bridgeCompletionWeight, ite_eq_left ⟨hs, hcut⟩]
  have hh := hn ((n - 1 - ∑ i, ω i) - 1) (by simpa only [hcast] using hω)
  simpa only [Nat.sub_add_cancel hq] using hh

end CriticalTrees.Cauchy
