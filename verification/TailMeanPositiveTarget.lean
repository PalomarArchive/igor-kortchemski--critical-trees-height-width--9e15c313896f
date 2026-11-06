module

import CriticalTrees.Cauchy.TailMeanDefinitions
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true
-- Strengthens early target3 with the required derived positivity companion.
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  ∀ x : ℝ, 0 < Cauchy.tailFirstMoment μ x)
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  (∀ x : ℝ, 0 < Cauchy.tailFirstMoment μ x) ∧
  Tendsto (fun n : ℕ => Cauchy.localMassCoefficient μ n / Cauchy.tailFirstMoment μ n) atTop (𝓝 0))
