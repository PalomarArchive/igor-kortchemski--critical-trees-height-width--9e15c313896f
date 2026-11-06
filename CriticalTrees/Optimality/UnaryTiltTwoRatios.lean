module

public import CriticalTrees.Optimality.UnaryTiltRatios
public import CriticalTrees.Probability.ExponentialTwoMassRatio
public import CriticalTrees.Probability.FiniteExponentialRate

/-! # Exact ratio under different tilts at the two target means -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

theorem unaryTiltLaw_change_two_ratio {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θr θs ar as_ : ℝ)
    (m : ℕ) (hm : 1 ≤ m) (k l : ℤ)
    (hk : (k : ℝ) = (m : ℝ) * ar) (hl : (l : ℝ) = (m : ℝ) * as_)
    (hden : 0 < integerSumMass (unaryTiltLaw ν h0 c θs) (m - 1) l) :
    0 < integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ∧
    integerSumMass (unaryPerturbationLaw ν h0 c) m k /
        integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l =
      (finiteExpPartition (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θs /
        ∑ j, (unaryWeights ν c j : ℝ)) *
      (finiteExpRate (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θr ar /
        finiteExpRate (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θs as_) ^ m *
      (integerSumMass (unaryTiltLaw ν h0 c θr) m k /
        integerSumMass (unaryTiltLaw ν h0 c θs) (m - 1) l) := by
  let w := unaryWeights ν c
  let x : Fin (K + 1) → ℝ := fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)
  let S : ℝ := ∑ i, (w i : ℝ)
  have hS : 0 < S := by
    have h := pos_iff_ne_zero.mpr (unaryWeights_sum_ne_zero ν h0 c)
    dsimp [S, w]
    exact_mod_cast h
  have hMs : 0 < finiteExpPartition w x θs / S :=
    div_pos (finiteExpPartition_pos _ (unaryWeights_sum_ne_zero ν h0 c) _ θs) hS
  have hp : integerSumMass (unaryPerturbationLaw ν h0 c) m k =
      (finiteExpPartition w x θr / S) ^ m * Real.exp (-θr * ((m : ℝ) * ar)) *
        integerSumMass (unaryTiltLaw ν h0 c θr) m k := by
    rw [← hk]
    exact unaryTiltLaw_change_sum ν h0 c θr m k
  have hq : integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l =
      (finiteExpPartition w x θs / S) ^ (m - 1) * Real.exp (-θs * ((m : ℝ) * as_)) *
        integerSumMass (unaryTiltLaw ν h0 c θs) (m - 1) l := by
    rw [← hl]
    exact unaryTiltLaw_change_sum ν h0 c θs (m - 1) l
  have h := ratio_of_two_exponential_mass_identities m hm hMs hden hp hq
  have heq : (finiteExpPartition w x θr / S * Real.exp (-θr * ar)) /
      (finiteExpPartition w x θs / S * Real.exp (-θs * as_)) =
      finiteExpRate w x θr ar / finiteExpRate w x θs as_ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ hS.ne']
    rfl
  simpa only [heq] using h

end CriticalTrees.Optimality
