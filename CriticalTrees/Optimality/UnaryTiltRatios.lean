module

public import CriticalTrees.Optimality.UnaryTilt
public import CriticalTrees.Probability.ExponentialMassRatio
public import CriticalTrees.Probability.IntegerSumMass

/-! # Exact same-tilt ratio for the actual integer sum masses -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

theorem unaryTiltLaw_change_ratio {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) (m : ℕ) (hm : 1 ≤ m) (k l : ℤ)
    (hden : 0 < integerSumMass (unaryTiltLaw ν h0 c θ) (m - 1) l) :
    0 < integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ∧
    integerSumMass (unaryPerturbationLaw ν h0 c) m k /
        integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l =
      (finiteExpPartition (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ /
        ∑ j, (unaryWeights ν c j : ℝ)) * Real.exp (-θ * ((k : ℝ) - l)) *
      (integerSumMass (unaryTiltLaw ν h0 c θ) m k /
        integerSumMass (unaryTiltLaw ν h0 c θ) (m - 1) l) := by
  have hsum : (0 : ℝ) < ∑ i, (unaryWeights ν c i : ℝ) := by
    have h := pos_iff_ne_zero.mpr (unaryWeights_sum_ne_zero ν h0 c)
    exact_mod_cast h
  have hM : 0 < finiteExpPartition (unaryWeights ν c)
      (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ / ∑ j, (unaryWeights ν c j : ℝ) :=
    div_pos (finiteExpPartition_pos _ (unaryWeights_sum_ne_zero ν h0 c) _ θ) hsum
  apply ratio_of_exponential_mass_identities (m - 1) hM hden
  · simpa only [Nat.sub_add_cancel hm, integerSumMass, measureReal_def] using
      unaryTiltLaw_change_sum ν h0 c θ m k
  · exact unaryTiltLaw_change_sum ν h0 c θ (m - 1) l

end CriticalTrees.Optimality
