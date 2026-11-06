module

import CriticalTrees
open MeasureTheory
open scoped ENNReal BigOperators
open CriticalTrees
set_option pp.funBinderTypes true
set_option pp.explicit true
-- O03a: corrected division-free form of source lem:large_degree_is_large.
-- Offspring cutoff N corresponds to increments < N; exceptional increment N
-- is offspring N+1. The last sum target is n-N-2 because there are n-1 offspring.
#check (∀ (μ : PMF ℕ) (n N : ℕ) (_hn : Law.Admissible μ n)
    (_hsize : N+1 < n) (hμ : ∃ k ∈ {k : ℕ | k ≤ N}, k ∈ μ.support),
    let ρ := μ.filter {k : ℕ | k ≤ N} hμ
    Law.sizeLaw μ n {t : PlaneTree | t.maxDegree ≤ N} *
      (n : ℝ≥0∞) * μ (N+1) *
      (Measure.pi (fun _ : Fin (n-1) => ρ.toMeasure)) {ω | (∑ i, ω i) = n-N-2} ≤
      (Measure.pi (fun _ : Fin n => ρ.toMeasure)) {ω | (∑ i, ω i) = n-1})
-- O03b: actual real-quotient version, with the necessary positive denominator.
#check (∀ (μ : PMF ℕ) (n N : ℕ) (_hn : Law.Admissible μ n)
    (_hsize : N+1 < n) (hμ : ∃ k ∈ {k : ℕ | k ≤ N}, k ∈ μ.support),
    let ρ := μ.filter {k : ℕ | k ≤ N} hμ
    0 < μ (N+1) →
    0 < (Measure.pi (fun _ : Fin (n-1) => ρ.toMeasure)) {ω | (∑ i, ω i) = n-N-2} →
    (Law.sizeLaw μ n {t : PlaneTree | t.maxDegree ≤ N}).toReal ≤
      ((Measure.pi (fun _ : Fin n => ρ.toMeasure)) {ω | (∑ i, ω i) = n-1}).toReal /
        ((n : ℝ) * (μ (N+1)).toReal *
          ((Measure.pi (fun _ : Fin (n-1) => ρ.toMeasure))
            {ω | (∑ i, ω i) = n-N-2}).toReal))
