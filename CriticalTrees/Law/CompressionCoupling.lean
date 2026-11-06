module

public import CriticalTrees.Law.Compression
public import CriticalTrees.Tree.FoataFuchs.DecodeConstruction
public import CriticalTrees.Tree.FoataFuchs.Compression

/-! # The source probability coupling for every valid degree vector -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Law

theorem degreeFinset_nonempty_of_valid {n : ℕ} (d : Fin n → ℕ)
    (hd : FoataFuchs.ValidDegree d) : (degreeFinset d).Nonempty := by
  obtain ⟨w⟩ := FoataFuchs.wordSpace_nonempty d hd
  exact ⟨(FoataFuchs.decode d hd w).val,
    (mem_degreeFinset d _).mpr (FoataFuchs.decode d hd w).property⟩

/-- The exact stable relabelling supplies a probability coupling for every
valid degree vector, including the singleton. Nonemptiness is proved. -/
theorem compression_probability_coupling {n : ℕ} (d : Fin n → ℕ)
    (hd : FoataFuchs.ValidDegree d) :
    let σ := Compression.permutation d
    let d' := Compression.transportedDegrees d σ
    FoataFuchs.ValidDegree d' ∧ FoataFuchs.IsCompressed d' ∧
      IsProbabilityMeasure (degreeRelabelCoupling d σ) ∧
      Measure.map Prod.fst (degreeRelabelCoupling d σ) =
        Measure.uniformOfFinset (degreeFinset d) ∧
      Measure.map Prod.snd (degreeRelabelCoupling d σ) =
        Measure.uniformOfFinset (degreeFinset d') ∧
      (∀ᵐ p ∂degreeRelabelCoupling d σ, p.1.height = p.2.height) := by
  exact ⟨FoataFuchs.validDegree_transport d hd _, FoataFuchs.isCompressed_transport d,
    isProbabilityMeasure_degreeRelabelCoupling d _ (degreeFinset_nonempty_of_valid d hd),
    degreeRelabelCoupling_fst d _, degreeRelabelCoupling_snd d _,
    degreeRelabelCoupling_height d _⟩

theorem uniform_degree_height_event_compression {n : ℕ} (d : Fin n → ℕ)
    (A : Set ℕ) :
    Measure.uniformOfFinset (degreeFinset d) {T | T.height ∈ A} =
      Measure.uniformOfFinset
        (degreeFinset (Compression.transportedDegrees d (Compression.permutation d)))
        {T | T.height ∈ A} := by
  have h := congrArg (fun ν : Measure ℕ => ν A) (uniform_degree_height_compression d)
  simpa only [Measure.map_apply measurable_from_top (Set.to_countable A).measurableSet,
    Set.preimage] using h

end CriticalTrees.Law
