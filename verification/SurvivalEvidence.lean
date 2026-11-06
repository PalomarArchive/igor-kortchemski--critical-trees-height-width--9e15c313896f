module

import CriticalTrees

open CriticalTrees
set_option pp.funBinderTypes true

example (μ : PMF ℕ) (hm : Law.IsCritical μ) (s : ℝ) (hs : 0 ≤ s) (hsone : s ≤ 1) :
    Cauchy.ell μ s = ∑' k : ℕ,
      Cauchy.tailCoefficient μ k * (1 - (1 - s) ^ (k + 1)) :=
  Cauchy.ell_eq_tail_series μ hm hs hsone

example (μ : PMF ℕ) (n : ℕ) :
    Cauchy.survival μ (n + 1) = Cauchy.survival μ n * (1 - Cauchy.ell μ (Cauchy.survival μ n)) :=
  Cauchy.survival_succ μ n

example (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (1 / (1 - Cauchy.ell μ (Cauchy.survival μ n))) *
        (Cauchy.ell μ (Cauchy.survival μ n) / Cauchy.ell μ (Cauchy.survival μ (n + 1))) ≤
          1 + C * Cauchy.ell μ (Cauchy.survival μ n) :=
  Cauchy.exists_survival_ratio_bound μ hm hne

#check @Cauchy.survival_ratio_bound
#check @Cauchy.survival_eq_tsum_height_of_critical
#check @Cauchy.toLocallyFinite_mem_extinctBy_iff
#check @Cauchy.summable_residual_series
#check @Cauchy.summable_tailCoefficient
#check @Cauchy.ell_pos
#check @Cauchy.survival_pos
#print Cauchy.survival
#print Cauchy.pgf
#print Cauchy.ell
#print Cauchy.tailCoefficient
#print PlaneTree.weight
#print Law.IsCritical
