module

public import CriticalTrees.Optimality.UnaryPerturbation
public import CriticalTrees.Probability.FiniteExponentialCalculus

/-! # Exact normalization and starting mean of the finite tilt family -/

@[expose] public section

open CriticalTrees.Probability
open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

theorem unaryWeights_real_sum {K : ℕ} (hK : 1 ≤ K)
    (ν : Fin (K + 1) → ℝ≥0) (c : ℝ≥0) :
    (∑ i, (unaryWeights ν c i : ℝ)) = (∑ i, (ν i : ℝ)) + c := by
  exact_mod_cast unaryWeights_sum hK ν c

theorem unaryExpPartition_zero {K : ℕ} (hK : 1 ≤ K)
    (ν : Fin (K + 1) → ℝ≥0) (c : ℝ≥0) :
    finiteExpPartition (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) 0 =
      (∑ i, (ν i : ℝ)) + c := by
  simp only [finiteExpPartition, zero_mul, Real.exp_zero, mul_one]
  exact unaryWeights_real_sum hK ν c

theorem unaryExpFirstMoment_zero {K : ℕ}
    (ν : Fin (K + 1) → ℝ≥0) (c : ℝ≥0) (ε δ : ℝ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε)
    (hmean : (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ) :
    finiteExpMoment (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) 1 0 = -δ := by
  have ht (i : Fin (K + 1)) :
      (unaryWeights ν c i : ℝ) * (((i.val : ℤ) - 1 : ℤ) : ℝ) =
        (i.val : ℝ) * (ν i : ℝ) - (ν i : ℝ) := by
    by_cases hi : i.val = 1
    · simp [unaryWeights, hi]
    · simp only [unaryWeights, hi, ite_false, add_zero, Int.cast_sub, Int.cast_natCast,
        Int.cast_one]
      ring
  simp only [finiteExpMoment, zero_mul, Real.exp_zero, mul_one, pow_one, ht,
    Finset.sum_sub_distrib]
  linarith

theorem unaryExpMean_zero_le {K : ℕ} (hK : 1 ≤ K)
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0) (c : ℝ≥0) (ε δ : ℝ)
    (hδ : 0 ≤ δ) (hc : (c : ℝ) ≤ ε)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε)
    (hmean : (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ) :
    finiteExpMean (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) 0 ≤ -δ := by
  have hpos := finiteExpPartition_pos (unaryWeights ν c)
    (unaryWeights_sum_ne_zero ν h0 c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) 0
  rw [unaryExpPartition_zero hK, hmass] at hpos
  rw [finiteExpMean, unaryExpFirstMoment_zero ν c ε δ hmass hmean,
    unaryExpPartition_zero hK, hmass]
  apply (div_le_iff₀ hpos).mpr
  nlinarith

theorem unaryStep_abs_le {K : ℕ} (i : Fin (K + 1)) :
    |(((i.val : ℤ) - 1 : ℤ) : ℝ)| ≤ (K : ℝ) + 1 := by
  rw [abs_le]
  have hi : (i.val : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) K]

end CriticalTrees.Optimality
