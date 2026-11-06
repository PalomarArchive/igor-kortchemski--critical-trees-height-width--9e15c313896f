module

import CriticalTrees
open CriticalTrees Filter
open scoped Topology
set_option pp.funBinderTypes true

example (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (y : ℝ) (hy : 0 ≤ y) :
    0 < Cauchy.inverseSurvivalScale μ y ∧ Cauchy.inverseSurvivalScale μ y ≤ 1 ∧
    Cauchy.survivalScale μ (Cauchy.inverseSurvivalScale μ y) = y :=
  ⟨(Cauchy.inverseSurvivalScale_mem μ y).1, (Cauchy.inverseSurvivalScale_mem μ y).2,
    Cauchy.survivalScale_inverse μ hm hne hy⟩
example (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (s : ℝ) (hs : 0 < s) (hsone : s ≤ 1) :
    Cauchy.inverseSurvivalScale μ (Cauchy.survivalScale μ s) = s :=
  Cauchy.inverse_survivalScale μ hm hne ⟨hs, hsone⟩
example (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) < Cauchy.survivalScale μ (Cauchy.survival μ n) ∧
      Cauchy.survivalScale μ (Cauchy.survival μ n) <
        (n : ℝ) - C * Real.log (Cauchy.inverseSurvivalScale μ n) :=
  Cauchy.inverse_survival_bounds μ hm hne
example (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (fun n : ℕ => Real.log (Cauchy.inverseSurvivalScale μ n) / (n : ℝ)) atTop (𝓝 0) :=
  Cauchy.inverse_log_div_tendsto_zero μ hm hne

#check @Cauchy.inverse_survival_bounds
#check @Cauchy.inverse_log_div_tendsto_zero
#check @Cauchy.integral_ell_inverse
#check @Cauchy.generationIntegral_bounds
#check @Cauchy.continuousOn_inverseSurvivalScale
#check @Cauchy.survival_tendsto_zero
#print Cauchy.survivalScale
#print Cauchy.inverseSurvivalScale
