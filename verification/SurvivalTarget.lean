module

import CriticalTrees.Cauchy.SurvivalDefinitions

open CriticalTrees
set_option pp.funBinderTypes true

-- Proposed exact source series, with index k=0 representing printed index 1.
#check (∀ (μ : PMF ℕ), Law.IsCritical μ → ∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
  Cauchy.ell μ s = ∑' k : ℕ,
    Cauchy.tailCoefficient μ k * (1 - (1 - s) ^ (k + 1)))
#check (∀ (μ : PMF ℕ), Law.IsCritical μ → ∀ (n : ℕ),
  Cauchy.survival μ (n + 1) = Cauchy.survival μ n * (1 - Cauchy.ell μ (Cauchy.survival μ n)))
-- Stronger helper: no Cauchy hypothesis, all non-unary critical laws, n=0 included.
-- Source lem:1 follows only once the actual local-Cauchy assumptions are supplied.
#check (∀ (μ : PMF ℕ), Law.IsCritical μ → μ 1 ≠ 1 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
  (1 / (1 - Cauchy.ell μ (Cauchy.survival μ n))) *
    (Cauchy.ell μ (Cauchy.survival μ n) / Cauchy.ell μ (Cauchy.survival μ (n + 1))) ≤
      1 + C * Cauchy.ell μ (Cauchy.survival μ n))
#print Cauchy.pgf
#print Cauchy.survival
#print Cauchy.ell
#print Cauchy.tailCoefficient
#print LocallyFinite.extinctBy
#print Law.IsCritical
