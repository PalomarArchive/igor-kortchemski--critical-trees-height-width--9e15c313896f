module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Eventual nonvanishing from a self-ratio limit

The statement is independent of any regular-variation definition. Totalized
real division makes the self-ratio zero at a zero of the original function.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- Convergence of a self-ratio to one excludes zeros eventually, along any
filter and for any indexing type. -/
theorem eventually_ne_zero_of_self_div_tendsto {α : Type*} {l : Filter α}
    {L : α → ℝ} (hL : Tendsto (fun x => L x / L x) l (𝓝 1)) :
    ∀ᶠ x in l, L x ≠ 0 := by
  filter_upwards [hL.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)] with x hx
  intro hz
  apply hx
  simp only [hz, zero_div]

/-- Eventual nonvanishing along real infinity also holds on the natural-number
samples. No monotonicity or regularity assumption is needed. -/
theorem eventually_ne_zero_nat_of_self_div_tendsto {L : ℝ → ℝ}
    (hL : Tendsto (fun x => L x / L x) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, L (n : ℝ) ≠ 0 :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ne_zero_of_self_div_tendsto hL)

end CriticalTrees.Probability
