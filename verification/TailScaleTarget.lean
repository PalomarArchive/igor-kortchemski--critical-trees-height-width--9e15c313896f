module

import CriticalTrees.Cauchy.TailScaleDefinitions
import CriticalTrees.Cauchy.ScaleDefinitions
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ → ∀ y : ℝ, 1 ≤ y →
  IntervalIntegrable (fun x : ℝ => 1 / (x * Cauchy.tailFirstMoment μ x)) volume 1 y)
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  StableTrees.SlowlyVarying (Cauchy.tailScaleIntegral μ) ∧
  Tendsto (Cauchy.tailScaleIntegral μ) atTop atTop)
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  Tendsto (fun y : ℝ => Cauchy.scaleIntegral μ y / Cauchy.tailScaleIntegral μ y) atTop (𝓝 1))
#check (∀ μ : PMF ℕ, Cauchy.IsLocalCauchy μ →
  Tendsto (fun y : ℝ => Cauchy.tailFirstMoment μ y * Cauchy.tailScaleIntegral μ y) atTop atTop)
#print Cauchy.tailScaleIntegral
#print Cauchy.scaleIntegral
