module

public import CriticalTrees.Probability.ConvergingShift
public import CriticalTrees.Probability.CompactUniformity

/-! # Compact uniformity for measurable asymptotically fixed-shift invariant functions -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem eventually_uniform_shift_zero {h : ℝ → ℝ} (hh : Measurable h)
    (hshift : ∀ v : ℝ, Tendsto (fun t => h (t + v) - h t) atTop (𝓝 0))
    {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ v ∈ K, |h (t + v) - h t| < ε := by
  apply eventually_uniform_abs_lt_of_compact_sequential hK ?_ hε
  intro t v a _ ht _ hv
  exact tendsto_converging_shift_zero hh hshift ht hv

end CriticalTrees.Probability
