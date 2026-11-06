module

public import CriticalTrees.Law.LabelingLaw
public import CriticalTrees.Tree.Compression
public import CriticalTrees.Probability.UniformTransport
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Uniform degree-fibre laws under the actual relabelling map -/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace CriticalTrees.Law

noncomputable section

variable {n : ℕ}

theorem mem_degreeFinset (d : Fin n → ℕ) (T : LabeledTree n) :
    T ∈ degreeFinset d ↔ T.degree = d := by
  change T ∈ (degreeFinset d : Set (LabeledTree n)) ↔ _
  rw [coe_degreeFinset]
  rfl

theorem image_degreeFinset_relabel (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (degreeFinset d).image (fun T => T.relabel σ) =
      degreeFinset (Compression.transportedDegrees d σ) := by
  ext T
  simp only [Finset.mem_image, mem_degreeFinset]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact Compression.degree_relabel_eq_transported S σ d hS
  · intro hT
    refine ⟨T.relabel σ.symm, ?_, ?_⟩
    · simpa only [Compression.transportedDegrees_symm] using
        Compression.degree_relabel_eq_transported T σ.symm
          (Compression.transportedDegrees d σ) hT
    · simpa only [Equiv.symm_symm] using T.relabel_symm_relabel σ.symm

theorem map_uniform_degree_relabel (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Measure.map (fun T : LabeledTree n => T.relabel σ)
      (Measure.uniformOfFinset (degreeFinset d)) =
        Measure.uniformOfFinset (degreeFinset (Compression.transportedDegrees d σ)) := by
  rw [Probability.map_uniformOfFinset_image (degreeFinset d)
    (fun T : LabeledTree n => T.relabel σ) measurable_from_top
    (LabeledTree.relabelEquiv σ).injective.injOn, image_degreeFinset_relabel]

theorem uniform_degree_height_relabel (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Measure.map LabeledTree.height (Measure.uniformOfFinset (degreeFinset d)) =
      Measure.map LabeledTree.height
        (Measure.uniformOfFinset (degreeFinset (Compression.transportedDegrees d σ))) := by
  rw [← map_uniform_degree_relabel d σ,
    Measure.map_map measurable_from_top measurable_from_top]
  congr 1
  funext T
  exact (T.height_relabel σ).symm

/-- The explicit graph coupling induced by renaming the actual vertex labels. -/
def degreeRelabelCoupling (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Measure (LabeledTree n × LabeledTree n) :=
  Measure.map (fun T : LabeledTree n => (T, T.relabel σ))
    (Measure.uniformOfFinset (degreeFinset d))

theorem degreeRelabelCoupling_fst (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Measure.map Prod.fst (degreeRelabelCoupling d σ) =
      Measure.uniformOfFinset (degreeFinset d) := by
  rw [degreeRelabelCoupling, Measure.map_map measurable_fst measurable_from_top]
  exact Measure.map_id

theorem degreeRelabelCoupling_snd (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Measure.map Prod.snd (degreeRelabelCoupling d σ) =
      Measure.uniformOfFinset (degreeFinset (Compression.transportedDegrees d σ)) := by
  rw [degreeRelabelCoupling, Measure.map_map measurable_snd measurable_from_top]
  exact map_uniform_degree_relabel d σ

theorem degreeRelabelCoupling_height (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ p ∂degreeRelabelCoupling d σ, p.1.height = p.2.height := by
  unfold degreeRelabelCoupling
  apply ae_map_iff measurable_from_top.aemeasurable
    (Set.to_countable _).measurableSet |>.mpr
  exact Filter.Eventually.of_forall (fun T => (T.height_relabel σ).symm)

theorem isProbabilityMeasure_degreeRelabelCoupling (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (hd : (degreeFinset d).Nonempty) :
    IsProbabilityMeasure (degreeRelabelCoupling d σ) := by
  have := Probability.isProbabilityMeasure_uniformOfFinset (degreeFinset d) hd
  unfold degreeRelabelCoupling
  infer_instance

/-- Specialization to the exact stable compression used in the manuscript. -/
theorem uniform_degree_height_compression (d : Fin n → ℕ) :
    Measure.map LabeledTree.height (Measure.uniformOfFinset (degreeFinset d)) =
      Measure.map LabeledTree.height (Measure.uniformOfFinset
        (degreeFinset (Compression.transportedDegrees d (Compression.permutation d)))) :=
  uniform_degree_height_relabel d (Compression.permutation d)

end
end CriticalTrees.Law
