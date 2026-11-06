module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Infinite mass and moment identities from vanishing finite deficits -/

@[expose] public section

open Filter
open scoped BigOperators Topology ENNReal

namespace CriticalTrees.Optimality

/-- Nonnegative finite masses and first moments are summable. A vanishing
finite deficit identifies their actual infinite sums. -/
theorem sparse_mass_limits (n : ℕ → ℕ) (p : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hmass : ∀ k, ∑ i ∈ Finset.range k, p i ≤ 1)
    (hmoment : ∀ k, ∑ i ∈ Finset.range k, (n i : ℝ) * p i ≤
      ∑ i ∈ Finset.range k, p i)
    (hdeficit : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, p i) -
      ∑ i ∈ Finset.range k, (n i : ℝ) * p i) atTop (𝓝 0)) :
    Summable p ∧ Summable (fun i => (n i : ℝ) * p i) ∧
      (∑' i, (n i : ℝ) * p i) = ∑' i, p i ∧ (∑' i, p i) ≤ 1 := by
  have hmoment_nonneg : ∀ i, 0 ≤ (n i : ℝ) * p i :=
    fun i => mul_nonneg (Nat.cast_nonneg _) (hp i)
  have hpsum : Summable p := summable_of_sum_range_le hp hmass
  have hmsum : Summable (fun i => (n i : ℝ) * p i) :=
    summable_of_sum_range_le hmoment_nonneg (fun k => (hmoment k).trans (hmass k))
  have hdiff : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, p i) -
      ∑ i ∈ Finset.range k, (n i : ℝ) * p i) atTop
      (𝓝 ((∑' i, p i) - ∑' i, (n i : ℝ) * p i)) :=
    hpsum.hasSum.tendsto_sum_nat.sub hmsum.hasSum.tendsto_sum_nat
  have heq : (∑' i, p i) - (∑' i, (n i : ℝ) * p i) = 0 :=
    tendsto_nhds_unique hdiff hdeficit
  exact ⟨hpsum, hmsum, (sub_eq_zero.mp heq).symm, Real.tsum_le_of_sum_range_le hp hmass⟩

/-- The exact nonnegative mass and weighted-moment inputs for completing the
remaining mass at the unary index and mapping to the sparse offspring support. -/
theorem sparse_mass_limits_ennreal (n : ℕ → ℕ) (p : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hmass : ∀ k, ∑ i ∈ Finset.range k, p i ≤ 1)
    (hmoment : ∀ k, ∑ i ∈ Finset.range k, (n i : ℝ) * p i ≤
      ∑ i ∈ Finset.range k, p i)
    (hdeficit : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, p i) -
      ∑ i ∈ Finset.range k, (n i : ℝ) * p i) atTop (𝓝 0)) :
    (∑' i, (n i : ℝ≥0∞) * ENNReal.ofReal (p i)) = (∑' i, ENNReal.ofReal (p i)) ∧
      (∑' i, ENNReal.ofReal (p i)) ≤ 1 := by
  obtain ⟨hpsum, hmsum, heq, hle⟩ := sparse_mass_limits n p hp hmass hmoment hdeficit
  have hmoment_nonneg : ∀ i, 0 ≤ (n i : ℝ) * p i :=
    fun i => mul_nonneg (Nat.cast_nonneg _) (hp i)
  constructor
  · calc
      _ = ∑' i, ENNReal.ofReal ((n i : ℝ) * p i) := by
        apply tsum_congr
        intro i
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (∑' i, (n i : ℝ) * p i) :=
        (ENNReal.ofReal_tsum_of_nonneg hmoment_nonneg hmsum).symm
      _ = ENNReal.ofReal (∑' i, p i) := congrArg ENNReal.ofReal heq
      _ = _ := ENNReal.ofReal_tsum_of_nonneg hp hpsum
  · rw [← ENNReal.ofReal_tsum_of_nonneg hp hpsum]
    exact ENNReal.ofReal_le_one.mpr hle

end CriticalTrees.Optimality
