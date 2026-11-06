module

import CriticalTrees.Tree.FoataFuchs.Sampling
import Mathlib.Probability.ConditionalProbability

set_option linter.unusedVariables false
open CriticalTrees MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.FoataFuchs

-- Actual sampling without replacement, conditioned on any nonnull observed prefix.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d)
  (p : List (Fin n)) (k : Fin (n - 1)) (hk : k.val = p.length)
  (hp : 0 < uniformWordLaw d (prefixEvent d p)) (i : Fin n),
  (uniformWordLaw d)[|prefixEvent d p] {w | w.val k = i} =
    ((d i - p.count i : ℕ) : ℝ≥0∞) / ((n - 1 - p.length : ℕ) : ℝ≥0∞))

-- The exact source lower bound, with k+1 being the paper's one-based position.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (K : ℕ)
  (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
  (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
  (p : List (Fin n)) (k : Fin (n - 1)) (hk : k.val = p.length)
  (hprefix : (k.val + 1 : ℝ) ≤ δ * n)
  (hp : 0 < uniformWordLaw d (prefixEvent d p)),
  1 - β / (1 - δ) - δ * K / (1 - δ) ≤
    ((uniformWordLaw d)[|prefixEvent d p] {w | GoodPosition d K w k}).toReal)

-- Genuine joint probability law with both marginals and pointwise domination
-- almost surely; the iid coin law is not inferred from marginal head bounds.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (K : ℕ)
  (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
  (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
  (L : ℕ) (hL : L ≤ n - 1) (hLδ : (L : ℝ) ≤ δ * n)
  (coin : PMF Bool)
  (hcoin : (coin true).toReal ≤ 1 - β / (1 - δ) - δ * K / (1 - δ)),
  ∃ ν : Measure (WordSpace d × (Fin L → Bool)), IsProbabilityMeasure ν ∧
    Measure.map Prod.fst ν = uniformWordLaw d ∧
    Measure.map Prod.snd ν = Probability.boolBlockLaw coin L ∧
    (∀ᵐ z ∂ν, ∀ j : Fin L, z.2 j = true →
      GoodPosition d K z.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL⟩))

end CriticalTrees.FoataFuchs
