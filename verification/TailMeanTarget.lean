module

import CriticalTrees.Cauchy.TailMeanDefinitions
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true
#print Cauchy.tailFirstMoment
#check (∀ μ : PMF ℕ, Law.IsCritical μ → ∀ x : ℝ,
  Cauchy.tailFirstMoment μ x = ∑' k : ℕ, if x ≤ (k : ℝ) then (k : ℝ) * (μ k).toReal else 0)
#check (∀ μ : PMF ℕ, Law.IsCritical μ → Tendsto (Cauchy.tailFirstMoment μ) atTop (𝓝 0))
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  Tendsto (fun n : ℕ => Cauchy.localMassCoefficient μ n / Cauchy.tailFirstMoment μ n) atTop (𝓝 0))
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ → StableTrees.SlowlyVarying (Cauchy.tailFirstMoment μ))
