module

public import CriticalTrees.Cauchy.IntegralScale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differentiating the actual integral only inside its valid domain -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Cauchy

theorem hasDerivAt_survivalScale (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (survivalScale μ) (-(1 / (x * ell μ x))) x := by
  have hc : ContinuousOn (fun t : ℝ => 1 / (t * ell μ t)) (Set.Ioo 0 1) :=
    (continuousOn_inverse_residual μ hm hne).mono Set.Ioo_subset_Ioc_self
  exact intervalIntegral.integral_hasDerivAt_left
    (intervalIntegrable_inverse_residual μ hm hne ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

end CriticalTrees.Cauchy
