module

import CriticalTrees
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true

example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) :
    Tendsto (fun x : ℝ => Cauchy.ellStar μ x / Cauchy.tailFirstMoment μ x)
      atTop (𝓝 1) := Cauchy.ellStar_div_tailFirstMoment_tendsto_one μ hμ
#check @Cauchy.ellStar_div_tailFirstMoment_tendsto_one
#check @Cauchy.ellStar_le_tailFirstMoment_area
#check @Cauchy.scaled_tailFirstMoment_le_ellStar
#check @Cauchy.integral_tailFirstMoment_eq
#check @Cauchy.integrable_atomResidual
#check @Cauchy.ell_eq_integral_atomResidual
#check @Probability.antitone_slowlyVarying_integral_tendsto_one
#check @Cauchy.ellStar_slowlyVarying
#print Cauchy.ellStar
#print Cauchy.tailFirstMoment
#print Cauchy.IsLocalCauchy

example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) :
    StableTrees.SlowlyVarying (Cauchy.ellStar μ) := Cauchy.ellStar_slowlyVarying μ hμ
example (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (y : ℝ) (hy : 1 ≤ y) :
    IntervalIntegrable (fun x : ℝ => 1 / (x * Cauchy.ellStar μ x)) volume 1 y :=
  Cauchy.intervalIntegrable_scaleIntegrand μ hm hne hy
#check @Cauchy.measurable_ellStar
#check @Cauchy.ellStar_pos
#check @Cauchy.continuousOn_ellStar
#check @Cauchy.intervalIntegrable_scaleIntegrand
