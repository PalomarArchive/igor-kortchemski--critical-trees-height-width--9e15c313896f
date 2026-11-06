module

import CriticalTrees.Cauchy.LocalCauchyDefinitions
import CriticalTrees.Cauchy.ScaleDefinitions
import CriticalTrees.Law.EventualAdmissible
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true
#print Cauchy.IsLocalCauchy
#print Cauchy.localMassCoefficient
#print Cauchy.localMassProfile
#check (∀ μ : PMF ℕ, Law.IsCritical μ → StableTrees.SlowlyVarying (Cauchy.localMassProfile μ) →
  Cauchy.IsLocalCauchy μ)
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ → μ 1 ≠ 1)
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ → Law.admissibleAtTop μ = atTop)
-- First analytic target: actual tail Karamata at integer arguments.
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  Tendsto (fun n : ℕ => (n : ℝ) * (μ.toMeasure {k : ℕ | n ≤ k}).toReal /
    Cauchy.localMassCoefficient μ n) atTop (𝓝 1))
#check (∀ μ : PMF ℕ, Law.IsCritical μ →
  Tendsto (Cauchy.ellStar μ) atTop (𝓝 0))
#check (∀ μ : PMF ℕ, Law.IsCritical μ → μ 1 ≠ 1 →
  Tendsto (Cauchy.scaleIntegral μ) atTop atTop)
