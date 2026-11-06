module

import CriticalTrees.Cauchy.TailMeanRatio
import CriticalTrees.Cauchy.ScaleLimits
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true
-- Source 712-720: actual PGF residual / actual truncated expectation.
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  Tendsto (fun x : ℝ => Cauchy.ellStar μ x / Cauchy.tailFirstMoment μ x) atTop (𝓝 1))
-- Source 720: the genuine integral scale is slowly varying and diverges.
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  StableTrees.SlowlyVarying (Cauchy.scaleIntegral μ) ∧
  Tendsto (Cauchy.scaleIntegral μ) atTop atTop)
#print Cauchy.ellStar
#print Cauchy.scaleIntegral
#print Cauchy.tailFirstMoment
#check @Cauchy.scaleIntegral_tendsto_atTop
