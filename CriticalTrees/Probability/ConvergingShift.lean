module

public import CriticalTrees.Probability.MovingShift

/-! # Fixed-shift convergence along converging shift parameters -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem tendsto_converging_shift_zero {h : ℝ → ℝ} (hh : Measurable h)
    (hshift : ∀ v : ℝ, Tendsto (fun t => h (t + v) - h t) atTop (𝓝 0))
    {t v : ℕ → ℝ} {a : ℝ} (ht : Tendsto t atTop atTop) (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun n => h (t n + v n) - h (t n)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n => t n + a) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b - a))] with n hn
    linarith
  have hdelta : Tendsto (fun n => v n - a) atTop (𝓝 0) := by
    simpa only [sub_self] using hv.sub_const a
  have hmoving := tendsto_moving_shift_zero hh hshift hbase hdelta
  have hfixed := (hshift a).comp ht
  have hid : (fun n => h (t n + v n) - h (t n)) =
      (fun n => (h (t n + a + (v n - a)) - h (t n + a)) +
        (h (t n + a) - h (t n))) := by
    funext n
    rw [show t n + a + (v n - a) = t n + v n by ring]
    ring
  rw [hid]
  simpa only [Function.comp_def, zero_add] using hmoving.add hfixed

end CriticalTrees.Probability
