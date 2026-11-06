module

import CriticalTrees.Cauchy.TailScale
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true
example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) (y : ℝ) (hy : 1 ≤ y) :
    IntervalIntegrable (fun x : ℝ => 1 / (x * Cauchy.tailFirstMoment μ x)) volume 1 y :=
  Cauchy.intervalIntegrable_tailScaleIntegrand μ hμ hy
example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) :
    StableTrees.SlowlyVarying (Cauchy.tailScaleIntegral μ) ∧
      Tendsto (Cauchy.tailScaleIntegral μ) atTop atTop :=
  Cauchy.tailScaleIntegral_slowlyVarying_and_tendsto μ hμ
example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) :
    Tendsto (fun y : ℝ => Cauchy.tailFirstMoment μ y * Cauchy.tailScaleIntegral μ y) atTop atTop :=
  Cauchy.tailFirstMoment_mul_tailScaleIntegral_tendsto_atTop μ hμ
#check @Cauchy.intervalIntegrable_tailScaleIntegrand
#check @Cauchy.tailScaleIntegral_slowlyVarying_and_tendsto
#check @Cauchy.tailFirstMoment_mul_tailScaleIntegral_tendsto_atTop
#print axioms Cauchy.intervalIntegrable_tailScaleIntegrand
#print axioms Cauchy.tailScaleIntegral_slowlyVarying_and_tendsto
#print axioms Cauchy.tailFirstMoment_mul_tailScaleIntegral_tendsto_atTop
#print axioms Probability.monotone_log_integral_bounds
#print axioms Probability.slowlyVarying_log_integral_div_tendsto_atTop
#print axioms Probability.slowlyVarying_monotone_log_integral
