module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! # Transporting a finite uniform law through an injective map -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CriticalTrees.Probability

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem isProbabilityMeasure_uniformOfFinset [MeasurableSingletonClass α]
    (F : Finset α) (hF : F.Nonempty) : IsProbabilityMeasure (Measure.uniformOfFinset F) := by
  apply isProbabilityMeasure_iff.mpr
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_pos.mpr hF).ne') (by simp)

theorem map_uniformOfFinset_image (F : Finset α) (f : α → β)
    (hf : Measurable f) (hinj : Set.InjOn f (F : Set α)) :
    Measure.map f (Measure.uniformOfFinset F) =
      Measure.uniformOfFinset (F.image f) := by
  classical
  rw [Measure.uniformOfFinset, Measure.map_finset_sum hf.aemeasurable,
    Measure.uniformOfFinset, Finset.card_image_of_injOn hinj]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]
  · exact hinj

theorem map_uniformOfFinset_equiv (F : Finset α) (e : α ≃ β)
    (he : Measurable e) :
    Measure.map e (Measure.uniformOfFinset F) =
      Measure.uniformOfFinset (F.image e) :=
  map_uniformOfFinset_image F e he e.injective.injOn

end CriticalTrees.Probability
