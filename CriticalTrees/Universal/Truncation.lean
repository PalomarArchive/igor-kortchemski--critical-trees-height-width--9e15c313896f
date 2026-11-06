module

public import CriticalTrees.Law.CriticalTruncation
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Bounded offspring variables under the original law

These truncations are evaluated under the original offspring PMF. Their real
expectations equal the finite first-moment partial sums already used by the
critical-truncation construction. They converge to one for a critical law.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Universal

/-- Retain the offspring value up to the cutoff, setting larger values to zero. -/
def boundedOffspring (K j : ℕ) : ℝ := if j ≤ K then (j : ℝ) else 0

@[simp] theorem boundedOffspring_of_le {K j : ℕ} (hj : j ≤ K) :
    boundedOffspring K j = (j : ℝ) := by rw [boundedOffspring, ite_eq_left hj]

@[simp] theorem boundedOffspring_eq_zero_of_lt {K j : ℕ} (hj : K < j) :
    boundedOffspring K j = 0 := by rw [boundedOffspring, ite_eq_right (by omega)]

theorem boundedOffspring_nonneg (K j : ℕ) : 0 ≤ boundedOffspring K j := by
  unfold boundedOffspring
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem boundedOffspring_le_cutoff (K j : ℕ) : boundedOffspring K j ≤ (K : ℝ) := by
  unfold boundedOffspring
  split_ifs with h
  · exact Nat.cast_le.mpr h
  · exact Nat.cast_nonneg _

theorem boundedOffspring_le (K j : ℕ) : boundedOffspring K j ≤ (j : ℝ) := by
  unfold boundedOffspring
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

@[fun_prop] theorem measurable_boundedOffspring (K : ℕ) :
    Measurable (boundedOffspring K) := measurable_of_countable _

theorem integrable_boundedOffspring (μ : PMF ℕ) (K : ℕ) :
    Integrable (boundedOffspring K) μ.toMeasure :=
  Integrable.of_mem_Icc 0 (K : ℝ) (measurable_boundedOffspring K).aemeasurable
    (Eventually.of_forall fun j => ⟨boundedOffspring_nonneg K j, boundedOffspring_le_cutoff K j⟩)

/-- The bounded real expectation is exactly the retained ENNReal first moment. -/
theorem integral_boundedOffspring (μ : PMF ℕ) (K : ℕ) :
    (∫ j : ℕ, boundedOffspring K j ∂μ.toMeasure) =
      (Law.criticalTruncationScale μ K).toReal := by
  rw [PMF.integral_eq_tsum μ (boundedOffspring K) (integrable_boundedOffspring μ K)]
  rw [tsum_eq_sum (s := Finset.range (K + 1)) (fun j hj => by
    have hjK : K < j := by
      have h : ¬ j < K + 1 := by simpa only [Finset.mem_range] using hj
      omega
    rw [boundedOffspring_eq_zero_of_lt hjK, smul_zero])]
  rw [Law.criticalTruncationScale,
    ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) (μ.apply_ne_top j))]
  apply Finset.sum_congr rfl
  intro j hj
  have hjK : j ≤ K := by have h := Finset.mem_range.mp hj; omega
  rw [boundedOffspring_of_le hjK, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  exact mul_comm _ _

/-- Criticality is the only moment assumption: bounded means tend to the full mean one. -/
theorem tendsto_integral_boundedOffspring {μ : PMF ℕ} (hm : Law.IsCritical μ) :
    Tendsto (fun K : ℕ => ∫ j : ℕ, boundedOffspring K j ∂μ.toMeasure) atTop (𝓝 1) := by
  simp_rw [integral_boundedOffspring]
  simpa only [Function.comp_def, ENNReal.toReal_one] using
    (ENNReal.continuousAt_toReal (x := 1) ENNReal.one_ne_top).tendsto.comp
      (Law.tendsto_criticalTruncationScale hm)

/-- Choose a positive cutoff whose original-law mean is within a prescribed margin of one. -/
theorem exists_positive_cutoff_mean_ge {μ : PMF ℕ} (hm : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ 1 - ε / 2 ≤ ∫ j : ℕ, boundedOffspring K j ∂μ.toMeasure := by
  have hev : ∀ᶠ K : ℕ in atTop,
      1 - ε / 2 < ∫ j : ℕ, boundedOffspring K j ∂μ.toMeasure :=
    (tendsto_integral_boundedOffspring hm).eventually
      (Ioi_mem_nhds (show 1 - ε / 2 < 1 by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right N 1),
    (hN (max N 1) (Nat.le_max_left N 1)).le⟩

/-- Low-degree and high-degree offspring masses partition each actual sample value. -/
theorem boundedOffspring_add_high (K j : ℕ) :
    boundedOffspring K j + (if K < j then (j : ℝ) else 0) = (j : ℝ) := by
  by_cases hj : j ≤ K
  · rw [boundedOffspring_of_le hj, ite_eq_right (by omega), add_zero]
  · rw [boundedOffspring_eq_zero_of_lt (by omega), ite_eq_left (by omega), zero_add]

/-- The exact mass split holds for any finite collection of sampled offspring values. -/
theorem sum_boundedOffspring_add_high {ι : Type*} (I : Finset ι) (ω : ι → ℕ) (K : ℕ) :
    (∑ i ∈ I, boundedOffspring K (ω i)) +
      (∑ i ∈ I, if K < ω i then (ω i : ℝ) else 0) = ∑ i ∈ I, (ω i : ℝ) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => boundedOffspring_add_high K (ω i))

/-- Replacing every offspring value by its bounded truncation only lowers the walk sum. -/
theorem sum_boundedOffspring_sub_one_le {ι : Type*} (I : Finset ι) (ω : ι → ℕ) (K : ℕ) :
    (∑ i ∈ I, (boundedOffspring K (ω i) - 1)) ≤ ∑ i ∈ I, ((ω i : ℝ) - 1) := by
  apply Finset.sum_le_sum
  intro i _
  exact sub_le_sub_right (boundedOffspring_le K (ω i)) 1

end CriticalTrees.Universal
