module

import CriticalTrees
open CriticalTrees Filter MeasureTheory
open scoped Topology
set_option pp.funBinderTypes true

example (μ : PMF ℕ) (hμ : Cauchy.IsLocalCauchy μ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (μ.toMeasure {k : ℕ | n ≤ k}).toReal /
      Cauchy.localMassCoefficient μ n) atTop (𝓝 1) := Cauchy.local_tail_karamata μ hμ
#check @Cauchy.local_tail_karamata
#check @Cauchy.tail_probability_ratio_tendsto_one
#check @Cauchy.integral_scaled_nat_floor_atom_tail
#check @Cauchy.tail_kernel_tendsto
#check @Cauchy.exists_tail_kernel_bound
#check @Cauchy.tail_kernel_integral_tendsto_one
#print Cauchy.IsLocalCauchy
#print Cauchy.localMassCoefficient
