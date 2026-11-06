module

public import CriticalTrees.Universal.Width

/-! # The ratio formulation of the proved universal width bound -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Universal

/-- Exact ratio version of width/size tending to zero in probability. -/
theorem tendsto_width_ratio_probability_zero (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (Law.sizeLaw μ n {t : PlaneTree | ε ≤ (t.width : ℝ)/(n:ℝ)}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  apply (tendsto_width_probability_zero μ hc hε).congr'
  filter_upwards [(eventually_ge_atTop 1).filter_mono
    (show Law.admissibleAtTop μ ≤ atTop from inf_le_left)] with n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  congr 2
  ext t
  exact (le_div_iff₀ hnpos).symm

end CriticalTrees.Universal
