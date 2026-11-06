module

import CriticalTrees
open CriticalTrees Filter
open scoped Topology
set_option pp.funBinderTypes true

example (μ : PMF ℕ) (L : ℝ → ℝ) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ)^2) : μ 1 ≠ 1 :=
  Cauchy.nonunary_of_local_mass μ L hL hmass
example (μ : PMF ℕ) (s : ℝ) (hs : 0 ≤ s) (hsone : s < 1) :
    Cauchy.pgf μ s = s + (1 - s) * Cauchy.ellStar μ (1 / (1 - s)) :=
  Cauchy.pgf_eq_ellStar μ s hs hsone
example (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (s : ℝ)
    (hs : 0 < s) (hsone : s ≤ 1) :
    Cauchy.survivalScale μ s = Cauchy.scaleIntegral μ (1 / s) :=
  Cauchy.survivalScale_eq_scaleIntegral μ hm hne s hs hsone

#check @Cauchy.local_survival_ratio_bound
#check @Cauchy.local_inverse_survival_bounds
#check @Cauchy.local_inverse_log_div_tendsto_zero
#check @Cauchy.survivalScale_survival_div_tendsto_one
#check @Cauchy.inverse_log_div_tendsto_zero_real
#print Cauchy.ellStar
#print Cauchy.scaleIntegral
#print StableTrees.SlowlyVarying
