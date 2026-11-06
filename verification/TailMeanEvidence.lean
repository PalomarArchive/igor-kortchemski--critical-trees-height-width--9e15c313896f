module

import CriticalTrees
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true

example (μ : PMF ℕ) (hm : Law.IsCritical μ) (x : ℝ) :
    Summable (fun k : ℕ => if x ≤ (k : ℝ) then (k : ℝ) * (μ k).toReal else 0) ∧
    Cauchy.tailFirstMoment μ x =
      ∑' k : ℕ, if x ≤ (k : ℝ) then (k : ℝ) * (μ k).toReal else 0 :=
  ⟨Cauchy.summable_tailFirstMoment_series μ hm x, Cauchy.tailFirstMoment_eq_tsum μ hm x⟩
example (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    Tendsto (Cauchy.tailFirstMoment μ) atTop (𝓝 0) := Cauchy.tailFirstMoment_tendsto_zero μ hm
example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) :
    (∀ x : ℝ, 0 < Cauchy.tailFirstMoment μ x) ∧
    Tendsto (fun n : ℕ => Cauchy.localMassCoefficient μ n / Cauchy.tailFirstMoment μ n)
      atTop (𝓝 0) := Cauchy.local_coefficient_tailFirstMoment μ hμ
example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) :
    StableTrees.SlowlyVarying (Cauchy.tailFirstMoment μ) :=
  Cauchy.tailFirstMoment_slowlyVarying μ hμ
#check @Cauchy.local_coefficient_tailFirstMoment
#check @Cauchy.tailFirstMoment_slowlyVarying
#check @Cauchy.tailFirstMoment_tendsto_zero
#check @Cauchy.tailFirstMoment_eq_tsum
#check @Cauchy.summable_tailFirstMoment_series
#check @Law.integrable_natCast_of_critical
#check @Cauchy.integrable_scaled_nat_floor_firstMoment_tail
#print Cauchy.tailFirstMoment
#print Cauchy.IsLocalCauchy
#print StableTrees.SlowlyVarying
