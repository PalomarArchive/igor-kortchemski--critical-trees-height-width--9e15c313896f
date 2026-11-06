module

public import CriticalTrees.Probability.SlowVariationUniformity

/-! # Slowly varying ratios along converging positive scale factors -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem slowlyVarying_ratio_of_tendsto_factor {L : ℝ → ℝ} (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun x => L (a * x) / L x) atTop (𝓝 1))
    {α : Type*} {l : Filter α} {x r : α → ℝ} {a : ℝ}
    (hx : Tendsto x l atTop) (hr : Tendsto r l (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun i => L (r i * x i) / L (x i)) l (𝓝 1) := by
  have hband : ∀ᶠ i in l, r i ∈ Set.Ioo (a / 2) (a + 1) :=
    hr.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb := eventually_uniform_slowlyVarying_ratio hmeas hpos hL (a := a / 2)
    (b := a + 1) (half_pos ha) hε
  filter_upwards [hx.eventually hb, hband] with i hi hri
  exact hi (r i) ⟨hri.1.le, hri.2.le⟩

end CriticalTrees.Probability
