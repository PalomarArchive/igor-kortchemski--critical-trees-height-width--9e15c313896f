module

import CriticalTrees.Cauchy.InverseDefinitions
open CriticalTrees Filter
open scoped Topology
set_option pp.funBinderTypes true

-- Essential characterization, not an inverse axiom or extra premise.
#check (∀ μ : PMF ℕ, Law.IsCritical μ → μ 1 ≠ 1 → ∀ y : ℝ, 0 ≤ y →
  0 < Cauchy.inverseSurvivalScale μ y ∧ Cauchy.inverseSurvivalScale μ y ≤ 1 ∧
  Cauchy.survivalScale μ (Cauchy.inverseSurvivalScale μ y) = y)
#check (∀ μ : PMF ℕ, Law.IsCritical μ → μ 1 ≠ 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
  Cauchy.inverseSurvivalScale μ (Cauchy.survivalScale μ s) = s)
-- Corrected source lem:2 excludes n=0, where the strict lower bound is false.
#check (∀ μ : PMF ℕ, Law.IsCritical μ → μ 1 ≠ 1 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
  (n : ℝ) < Cauchy.survivalScale μ (Cauchy.survival μ n) ∧
  Cauchy.survivalScale μ (Cauchy.survival μ n) <
    (n : ℝ) - C * Real.log (Cauchy.inverseSurvivalScale μ n))
-- Source lem:3 in a stronger critical-law form, if the proposed statement is valid.
#check (∀ μ : PMF ℕ, Law.IsCritical μ → μ 1 ≠ 1 →
  Tendsto (fun n : ℕ => Real.log (Cauchy.inverseSurvivalScale μ n) / (n : ℝ)) atTop (𝓝 0))
#print Cauchy.survivalScale
#print Cauchy.inverseSurvivalScale
