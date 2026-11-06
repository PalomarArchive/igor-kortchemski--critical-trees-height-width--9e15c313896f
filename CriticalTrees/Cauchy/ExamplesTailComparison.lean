module

public import CriticalTrees.Cauchy.ExamplesAnalysis
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Transferring ratio equivalents to summable tails

This purely analytic comparison does not assume regular variation.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Equivalent summable sequences with an eventually positive denominator
have equivalent tails. Values at finitely many early indices are immaterial. -/
theorem summable_tail_ratio_tendsto_one {u v : ℕ → ℝ}
    (hu : Summable u) (hv : Summable v) (hvpos : ∀ᶠ n in atTop, 0 < v n)
    (huv : Tendsto (fun n => u n / v n) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑' j : ℕ, u (j + N)) / ∑' j : ℕ, v (j + N))
      atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let c : ℝ := (a + 1) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((huv.eventually (Ioi_mem_nhds hc1)).and hvpos)
    filter_upwards [eventually_ge_atTop M] with N hN
    have hvN : Summable (fun j => v (j + N)) := (summable_nat_add_iff N).2 hv
    have huN : Summable (fun j => u (j + N)) := (summable_nat_add_iff N).2 hu
    have hpos : ∀ j : ℕ, 0 < v (j + N) := fun j =>
      (hM (j + N) (by omega)).2
    have htailpos : 0 < ∑' j : ℕ, v (j + N) :=
      hvN.tsum_pos (fun j => (hpos j).le) 0 (hpos 0)
    have hbound : c * (∑' j : ℕ, v (j + N)) ≤ ∑' j : ℕ, u (j + N) := by
      rw [← tsum_mul_left]
      apply Summable.tsum_le_tsum _ (hvN.mul_left c) huN
      intro j
      exact ((lt_div_iff₀ (hpos j)).mp (hM (j + N) (by omega)).1).le
    exact hac.trans_le ((le_div_iff₀ htailpos).mpr hbound)
  · intro a ha
    let c : ℝ := (a + 1) / 2
    have hca : c < a := by dsimp [c]; linarith
    have h1c : 1 < c := by dsimp [c]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((huv.eventually (Iio_mem_nhds h1c)).and hvpos)
    filter_upwards [eventually_ge_atTop M] with N hN
    have hvN : Summable (fun j => v (j + N)) := (summable_nat_add_iff N).2 hv
    have huN : Summable (fun j => u (j + N)) := (summable_nat_add_iff N).2 hu
    have hpos : ∀ j : ℕ, 0 < v (j + N) := fun j =>
      (hM (j + N) (by omega)).2
    have htailpos : 0 < ∑' j : ℕ, v (j + N) :=
      hvN.tsum_pos (fun j => (hpos j).le) 0 (hpos 0)
    have hbound : (∑' j : ℕ, u (j + N)) ≤ c * ∑' j : ℕ, v (j + N) := by
      rw [← tsum_mul_left]
      apply Summable.tsum_le_tsum _ huN (hvN.mul_left c)
      intro j
      exact ((div_lt_iff₀ (hpos j)).mp (hM (j + N) (by omega)).1).le
    exact ((div_le_iff₀ htailpos).mpr hbound).trans_lt hca

end CriticalTrees.Cauchy
