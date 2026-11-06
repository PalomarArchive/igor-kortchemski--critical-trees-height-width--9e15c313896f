module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Upper-tail expectations of an integrable real function vanish -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem tendsto_integral_upper_threshold_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Tendsto (fun x : ℝ => ∫ a, (if x ≤ f a then f a else 0) ∂μ) atTop (𝓝 0) := by
  have hm (x : ℝ) : Measurable (fun a => if x ≤ f a then f a else 0) :=
    hf.ite (measurableSet_le measurable_const hf) measurable_const
  have hb : ∀ᶠ x : ℝ in atTop, ∀ᵐ a ∂μ, ‖if x ≤ f a then f a else 0‖ ≤ ‖f a‖ := by
    apply Eventually.of_forall
    intro x
    apply Eventually.of_forall
    intro a
    split_ifs <;> simp
  have hl : ∀ᵐ a ∂μ, Tendsto (fun x : ℝ => if x ≤ f a then f a else 0) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (f a)] with x hx
    simp [not_le.mpr hx]
  have h := tendsto_integral_filter_of_dominated_convergence (fun a => ‖f a‖)
    (Eventually.of_forall fun x => (hm x).aestronglyMeasurable) hb hi.norm hl
  simpa only [integral_zero] using h

end CriticalTrees.Probability
