module

public import CriticalTrees.Probability.FiniteIntervalConvergence
public import CriticalTrees.Probability.TranslatedGoodPoint
import Mathlib.Tactic

/-! # Measurable fixed-shift convergence also controls vanishing moving shifts

Convergence in measure on two finite intervals gives a common good point after
translation. This is the analytic uniformity step needed for slowly varying
functions; no monotonicity or uniform convergence is assumed.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Probability

theorem tendsto_moving_shift_zero {h : ℝ → ℝ} (hh : Measurable h)
    (hshift : ∀ v : ℝ, Tendsto (fun t => h (t + v) - h t) atTop (𝓝 0))
    {t u : ℕ → ℝ} (ht : Tendsto t atTop atTop) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => h (t n + u n) - h (t n)) atTop (𝓝 0) := by
  have hub : ∀ᶠ n in atTop, u n ∈ Set.Ioo (-1 : ℝ) 1 :=
    hu.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have htu : Tendsto (fun n => t n + u n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b + 1)), hub] with n hn hun
    linarith [hun.1]
  let F : ℕ → ℝ → ℝ := fun n v => h (t n + v) - h (t n)
  let G : ℕ → ℝ → ℝ := fun n v => h (t n + u n + v) - h (t n + u n)
  have hFm : ∀ n, Measurable (F n) := fun n =>
    (hh.comp (measurable_const.add measurable_id)).sub measurable_const
  have hGm : ∀ n, Measurable (G n) := fun n =>
    (hh.comp (measurable_const.add measurable_id)).sub measurable_const
  have hFl : ∀ v, Tendsto (fun n => F n v) atTop (𝓝 0) := by
    intro v
    simpa only [F, Function.comp_def] using (hshift v).comp ht
  have hGl : ∀ v, Tendsto (fun n => G n v) atTop (𝓝 0) := by
    intro v
    simpa only [G, Function.comp_def] using (hshift v).comp htu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hFbad := tendsto_bad_interval_measure_zero hFm hFl (-1) 2 (ε / 2) hhalf
  have hGbad := tendsto_bad_interval_measure_zero hGm hGl 0 1 (ε / 2) hhalf
  have hFsmall := (tendsto_order.mp hFbad).2 (1 / 4) (by norm_num)
  have hGsmall := (tendsto_order.mp hGbad).2 (1 / 4) (by norm_num)
  filter_upwards [hub, hFsmall, hGsmall] with n hun hFn hGn
  obtain ⟨v, _, hFv, hGv⟩ := exists_translated_good_point ⟨hun.1.le, hun.2.le⟩ hFn hGn
  have hid : h (t n + u n) - h (t n) = F n (u n + v) - G n v := by
    dsimp [F, G]
    rw [add_assoc]
    ring
  rw [Real.dist_eq, sub_zero, hid]
  calc
    _ ≤ |F n (u n + v)| + |G n v| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add hFv hGv
    _ = ε := add_halves ε

end CriticalTrees.Probability
