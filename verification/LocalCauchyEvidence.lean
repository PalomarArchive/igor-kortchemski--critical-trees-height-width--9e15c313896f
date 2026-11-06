module

import CriticalTrees
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true

example (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hL : StableTrees.SlowlyVarying (Cauchy.localMassProfile μ)) : Cauchy.IsLocalCauchy μ :=
  Cauchy.isLocalCauchy_of_profile μ hm hL
example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) : μ 1 ≠ 1 := hμ.nonunary
example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) : Law.admissibleAtTop μ = atTop :=
  hμ.admissibleAtTop_eq_atTop
example (μ : PMF ℕ) (hm : Law.IsCritical μ) : Tendsto (Cauchy.ellStar μ) atTop (𝓝 0) :=
  Cauchy.ellStar_tendsto_zero μ hm
example (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (Cauchy.scaleIntegral μ) atTop atTop := Cauchy.scaleIntegral_tendsto_atTop μ hm hne

#check @Cauchy.isLocalCauchy_of_profile
#check @Cauchy.IsLocalCauchy.admissibleAtTop_eq_atTop
#check @Cauchy.ellStar_tendsto_zero
#check @Cauchy.scaleIntegral_tendsto_atTop
#check @Probability.tendsto_moving_shift_zero
#check @Probability.eventually_uniform_slowlyVarying_ratio
#check @Probability.exists_slowlyVarying_potter_upper
#print Cauchy.IsLocalCauchy
