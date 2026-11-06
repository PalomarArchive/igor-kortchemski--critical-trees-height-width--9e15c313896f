module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Small exceptional sets for pointwise convergence on a finite interval -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Probability

theorem tendsto_bad_interval_measure_zero {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, Measurable (f n))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (a b ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => volume {x : ℝ | x ∈ Set.Icc a b ∧ ε ≤ |f n x|}) atTop (𝓝 0) := by
  have hm : TendstoInMeasure (volume.restrict (Set.Icc a b)) f atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable)
      (Eventually.of_forall hlim)
  have ht := (tendstoInMeasure_iff_dist.mp hm) ε hε
  have heq (n : ℕ) :
      (volume.restrict (Set.Icc a b)) {x | ε ≤ dist (f n x) (0 : ℝ)} =
        volume {x : ℝ | x ∈ Set.Icc a b ∧ ε ≤ |f n x|} := by
    rw [Measure.restrict_apply (measurableSet_le measurable_const ((hf n).dist measurable_const))]
    congr 1
    ext x
    simp [and_comm]
  simpa only [heq] using ht

end CriticalTrees.Probability
