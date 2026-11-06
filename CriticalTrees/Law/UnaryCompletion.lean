module

public import CriticalTrees.Law.CriticalSupport
public import CriticalTrees.Probability.PMFMapMoment
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Completing a subprobability law by adding the residual mass at one

Equal first moment and total mass is the correct invariant before completion.
It becomes criticality after the residual mass is placed at offspring one.
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace CriticalTrees.Law

noncomputable def unaryCompletion (ν : ℕ → ℝ≥0∞) (hmass : ∑' k, ν k ≤ 1) : PMF ℕ :=
  ⟨fun k => ν k + if k = 1 then 1 - ∑' j, ν j else 0, by
    have hsum : (∑' k, (ν k + if k = 1 then 1 - ∑' j, ν j else 0)) = 1 := by
      rw [ENNReal.tsum_add]
      simp only [tsum_ite_eq]
      exact add_tsub_cancel_of_le hmass
    have h := (ENNReal.summable (f := fun k : ℕ =>
      ν k + if k = 1 then 1 - ∑' j, ν j else 0)).hasSum
    rw [hsum] at h
    exact h⟩

theorem unaryCompletion_apply (ν : ℕ → ℝ≥0∞) (hmass : ∑' k, ν k ≤ 1) (k : ℕ) :
    unaryCompletion ν hmass k = ν k + if k = 1 then 1 - ∑' j, ν j else 0 := rfl

theorem unaryCompletion_apply_of_ne_one (ν : ℕ → ℝ≥0∞) (hmass : ∑' k, ν k ≤ 1)
    (k : ℕ) (hk : k ≠ 1) : unaryCompletion ν hmass k = ν k := by
  simp only [unaryCompletion_apply, hk, ite_false, add_zero]

theorem unaryCompletion_apply_one (ν : ℕ → ℝ≥0∞) (hmass : ∑' k, ν k ≤ 1) :
    unaryCompletion ν hmass 1 = ν 1 + (1 - ∑' j, ν j) := by
  simp only [unaryCompletion_apply, ite_true]

theorem unaryCompletion_le (ν : ℕ → ℝ≥0∞) (hmass : ∑' k, ν k ≤ 1) (k : ℕ) :
    ν k ≤ unaryCompletion ν hmass k := by
  rw [unaryCompletion_apply]
  exact le_add_of_nonneg_right zero_le

theorem unaryCompletion_critical (ν : ℕ → ℝ≥0∞) (hmass : ∑' k, ν k ≤ 1)
    (hmean : (∑' k : ℕ, (k : ℝ≥0∞) * ν k) = ∑' k, ν k) :
    IsCritical (unaryCompletion ν hmass) := by
  unfold IsCritical
  simp_rw [unaryCompletion_apply, mul_add]
  rw [ENNReal.tsum_add, hmean]
  have hspike : (∑' k : ℕ, (k : ℝ≥0∞) *
      (if k = 1 then 1 - ∑' j, ν j else 0)) = 1 - ∑' j, ν j := by
    simp only [mul_ite, mul_zero]
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      simp [hk]
  rw [hspike]
  exact add_tsub_cancel_of_le hmass

theorem unaryCompletion_residual_le_prefix (ν : ℕ → ℝ≥0∞) (K : ℕ) :
    1 - ∑' j, ν j ≤ 1 - ∑ j ∈ Finset.range (K + 1), ν j := by
  gcongr
  exact ENNReal.sum_le_tsum _

/-- Completing masses on an index set and mapping the index one to offspring
one is critical when the support-weighted moment equals the retained mass. -/
theorem unaryCompletion_map_critical (ν : ℕ → ℝ≥0∞) (hmass : ∑' k, ν k ≤ 1)
    (f : ℕ → ℕ) (hf1 : f 1 = 1)
    (hmean : (∑' k : ℕ, (f k : ℝ≥0∞) * ν k) = ∑' k, ν k) :
    IsCritical ((unaryCompletion ν hmass).map f) := by
  unfold IsCritical
  rw [Probability.tsum_nat_mul_pmf_map]
  simp_rw [unaryCompletion_apply, mul_add]
  rw [ENNReal.tsum_add, hmean]
  have hspike : (∑' k : ℕ, (f k : ℝ≥0∞) *
      (if k = 1 then 1 - ∑' j, ν j else 0)) = 1 - ∑' j, ν j := by
    simp only [mul_ite, mul_zero]
    rw [tsum_eq_single 1]
    · simp [hf1]
    · intro k hk
      simp [hk]
  rw [hspike]
  exact add_tsub_cancel_of_le hmass

end CriticalTrees.Law
