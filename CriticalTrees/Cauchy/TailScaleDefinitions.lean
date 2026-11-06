module

public import CriticalTrees.Cauchy.TailMeanDefinitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The actual tail-expectation integral used in the Cauchy height scale

The paper's `h_n` is this function evaluated at `n E[Y 1{Y ≥ a_n}]`.
Integrability and scale asymptotics are conclusions to prove, not hypotheses.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

noncomputable def tailScaleIntegral (μ : PMF ℕ) (y : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..y, 1 / (x * tailFirstMoment μ x)

end CriticalTrees.Cauchy
