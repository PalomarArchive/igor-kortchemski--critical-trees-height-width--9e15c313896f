module

public import CriticalTrees.Cauchy.MaximalWeakLaw
public import CriticalTrees.Probability.ExponentialTruncation
import Mathlib.Tactic

/-! # Truncated increments for the no-large-jump bridge bound -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- The original increment is replaced by zero when it exceeds the cutoff. -/
noncomputable def truncatedStep (y : ℝ) (k : ℕ) : ℝ :=
  if (k : ℝ) - 1 ≤ y then (k : ℝ) - 1 else 0

/-- The truncated increment is bounded both below and above. -/
theorem truncatedStep_mem_Icc {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    truncatedStep y k ∈ Icc (-1) y := by
  unfold truncatedStep
  split_ifs with hk
  · exact ⟨by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hk⟩
  · exact ⟨by norm_num, hy⟩

theorem integrable_truncatedStep (μ : PMF ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (truncatedStep y) μ.toMeasure := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (y + 1)
  filter_upwards [] with k
  rw [Real.norm_eq_abs, abs_le]
  have hk := truncatedStep_mem_Icc hy k
  constructor <;> linarith [hk.1, hk.2]

theorem integrable_truncatedStep_sq (μ : PMF ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun k => truncatedStep y k ^ 2) μ.toMeasure := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((y + 1) ^ 2)
  filter_upwards [] with k
  have hk := truncatedStep_mem_Icc hy k
  have hlo := hk.1
  have hhi := hk.2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (y + 1 - truncatedStep y k),
    mul_nonneg (by linarith : 0 ≤ y + 1 + truncatedStep y k)
      (by linarith : 0 ≤ y + 1 - truncatedStep y k)]

/-- Criticality identifies the truncated mean with the negative upper-tail mean. -/
theorem integral_truncatedStep (μ : PMF ℕ) (hm : Law.IsCritical μ) {y : ℝ} (hy : 0 ≤ y) :
    (∫ k, truncatedStep y k ∂μ.toMeasure) =
      -(∫ k : ℕ, (if y < (k : ℝ) - 1 then (k : ℝ) - 1 else 0) ∂μ.toMeasure) := by
  have hs : Integrable (fun k : ℕ => (k : ℝ) - 1) μ.toMeasure :=
    (Law.integrable_natCast_of_critical μ hm).sub (integrable_const 1)
  have hu : Integrable (fun k : ℕ => if y < (k : ℝ) - 1 then (k : ℝ) - 1 else 0)
      μ.toMeasure := by
    convert hs.indicator ((Set.to_countable {k : ℕ | y < (k : ℝ) - 1}).measurableSet) using 1
    funext k
    simp [Set.indicator]
  have heq : (fun k : ℕ => truncatedStep y k +
      (if y < (k : ℝ) - 1 then (k : ℝ) - 1 else 0)) =
      (fun k : ℕ => (k : ℝ) - 1) := by
    funext k
    simp only [truncatedStep]
    split_ifs <;> simp_all <;> linarith
  have hmean : (∫ k : ℕ, ((k : ℝ) - 1) ∂μ.toMeasure) = 0 := by
    rw [integral_sub (Law.integrable_natCast_of_critical μ hm) (integrable_const 1),
      Law.integral_natCast_eq_one_of_critical μ hm]
    simp
  have h := congrArg (fun f : ℕ → ℝ => ∫ k, f k ∂μ.toMeasure) heq
  rw [integral_add (integrable_truncatedStep μ hy) hu, hmean] at h
  linarith

end CriticalTrees.Cauchy
