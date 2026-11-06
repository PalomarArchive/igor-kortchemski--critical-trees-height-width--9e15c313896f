module

public import CriticalTrees.Universal.Height
public import CriticalTrees.Universal.WidthRatio

/-! # Critical trees are neither too short nor too fat

The two limits in source `thm:height_critical0`, with actual size-conditioned
Bienaymé-tree laws and the paper's admissible-size filter. Heights count edges.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Universal

/-- Source `thm:height_critical0`: height/log(size) diverges in probability and
width/size vanishes in probability, for every critical offspring law. -/
theorem critical_height_width (μ : PMF ℕ) (hc : Law.IsCritical μ) :
    (∀ M : ℝ, Tendsto (fun n : ℕ =>
      (Law.sizeLaw μ n {t : PlaneTree | (t.height:ℝ)/Real.log (n:ℝ) ≤ M}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      (Law.sizeLaw μ n {t : PlaneTree | ε ≤ (t.width:ℝ)/(n:ℝ)}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0)) := by
  exact ⟨fun M => tendsto_height_div_log_probability_zero μ hc M,
    fun _ hε => tendsto_width_ratio_probability_zero μ hc hε⟩

end CriticalTrees.Universal
