module

import CriticalTrees.Optimality.LocalDeviation
open MeasureTheory
open scoped BigOperators NNReal ENNReal
set_option pp.funBinderTypes true
-- Exact independently reviewed source-shaped proposition, now supplied by the proof.
example : ∀ (K : ℕ) (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0),
  (∃ i : Fin (K + 1), i.val = 1 ∧ 0 < ν i) →
  (∃ i : Fin (K + 1), 2 ≤ i.val ∧ 0 < ν i) →
  ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    (∑ i, (ν i : ℝ)) = 1 - ε →
    (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ →
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ N : ℕ, ∀ m : ℕ, N < m →
      ∀ c : ℝ≥0, (c : ℝ) ≤ ε → ∀ s r : ℝ,
        0 ≤ s → s < δ → max s (δ / 2) < r → r ≤ δ →
        ∀ k ℓ : ℤ, (k : ℝ) = -(δ - r) * m → (ℓ : ℝ) = -(δ - s) * m →
          let p := CriticalTrees.Optimality.unaryPerturbationLaw ν h0 c
          ((Measure.pi (fun _ : Fin m => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal /
            ((Measure.pi (fun _ : Fin (m - 1) => p.toMeasure)) {ω | (∑ i, ω i) = ℓ}).toReal ≤
              q ^ ((r - s) * m) := by
  intro K ν h0 h1 hhigher ε δ hε hδ hmass hmean
  exact CriticalTrees.Optimality.local_deviation_ratio K ν h0 h1 hhigher ε δ hε hδ hmass hmean

#check @CriticalTrees.Optimality.local_deviation_ratio
#check @CriticalTrees.Optimality.local_deviation_ratio_with_positive_denominator
#print CriticalTrees.Probability.integerSumMass
#check @CriticalTrees.Optimality.eventually_local_deviation_small_gap
#check @CriticalTrees.Optimality.eventually_local_deviation_large_gap
