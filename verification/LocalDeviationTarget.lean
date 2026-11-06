module

import CriticalTrees
import CriticalTrees.Optimality.UnaryPerturbation
open MeasureTheory
open scoped BigOperators NNReal ENNReal
set_option pp.funBinderTypes true
-- Source lem:localLDP, full bounded-gap statement; c:NNReal represents c>=0.
-- The positivity of the atom at index1 and a higher atom are stated by witnesses,
-- so K=0,1 remain in the quantified type and have impossible source premises.
#check (∀ (K : ℕ) (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0),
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
              q ^ ((r - s) * m))
#check @CriticalTrees.Optimality.unaryPerturbationLaw_atom
#print CriticalTrees.Optimality.unaryPerturbationLaw
#print CriticalTrees.Optimality.unaryWeights
#check @CriticalTrees.Probability.finiteWeightLaw_apply_toReal
