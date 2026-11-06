module

public import CriticalTrees.Walk.FirstHit
public import CriticalTrees.LocallyFinite.ExcursionLaw

/-!
# Conditioning the actual iid walk on its first hitting time

The prefix of the actual infinite product has the ordinary finite product law.
Conditioning on its excursion event therefore gives exactly the finite
conditional excursion law, including the canonical zero law on null events.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalTrees.Walk

/-- The prefix marginal of the actual infinite iid sample is the finite iid product. -/
theorem map_prefixCounts (μ : PMF ℕ) (n : ℕ) :
    (sequenceLaw μ).map (prefixCounts n) = Measure.pi (fun _ : Fin n => μ.toMeasure) := by
  apply Measure.ext_of_singleton
  intro η
  rw [Measure.map_apply (measurable_prefixCounts n) (measurableSet_singleton η),
    Measure.pi_singleton]
  change sequenceLaw μ {ω | prefixCounts n ω = η} = ∏ i, μ.toMeasure {η i}
  rw [prefixCounts_mass]
  simp [PMF.toMeasure_apply_singleton]

/-- Arbitrary finite-prefix cylinder events have their genuine product probabilities. -/
theorem prefixCounts_preimage_mass (μ : PMF ℕ) (n : ℕ) (B : Set (Fin n → ℕ)) :
    sequenceLaw μ (prefixCounts n ⁻¹' B) =
      Measure.pi (fun _ : Fin n => μ.toMeasure) B := by
  have h := congrArg (fun ν : Measure (Fin n → ℕ) => ν B) (map_prefixCounts μ n)
  rwa [Measure.map_apply (measurable_prefixCounts n) (Set.to_countable B).measurableSet] at h

/-- The actual first-hit event depends on exactly the first `n` sample coordinates. -/
theorem hitEvent_eq_preimage_countExcursions (n : ℕ) :
    hitEvent n = prefixCounts n ⁻¹' countExcursions n := rfl

theorem measurableSet_hitEvent (n : ℕ) : MeasurableSet (hitEvent n) := by
  rw [hitEvent_eq_preimage_countExcursions]
  exact (Set.to_countable (countExcursions n)).measurableSet.preimage
    (measurable_prefixCounts n)

/-- Equality of actual infinite-walk and finite-prefix first-passage probabilities. -/
theorem hitEvent_mass (μ : PMF ℕ) (n : ℕ) :
    sequenceLaw μ (hitEvent n) =
      Measure.pi (fun _ : Fin n => μ.toMeasure) (countExcursions n) := by
  rw [hitEvent_eq_preimage_countExcursions, prefixCounts_preimage_mass]

/-- Conditioning the actual prefix on the actual hitting event equals finite-product
conditioning. No positivity assumption is needed for the canonical zero cases. -/
theorem conditional_prefixCounts (μ : PMF ℕ) (n : ℕ) (B : Set (Fin n → ℕ)) :
    (sequenceLaw μ)[|hitEvent n] (prefixCounts n ⁻¹' B) =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n] B := by
  rw [cond_apply (measurableSet_hitEvent n),
    cond_apply (Set.to_countable (countExcursions n)).measurableSet,
    hitEvent_mass]
  have hinter : hitEvent n ∩ prefixCounts n ⁻¹' B =
      prefixCounts n ⁻¹' (countExcursions n ∩ B) := by
    rw [hitEvent_eq_preimage_countExcursions, Set.preimage_inter]
  rw [hinter, prefixCounts_preimage_mass]

/-- The conditional finite prefix marginal as an equality of measures. -/
theorem map_conditional_prefixCounts (μ : PMF ℕ) (n : ℕ) :
    ((sequenceLaw μ)[|hitEvent n]).map (prefixCounts n) =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n] := by
  ext B hB
  rw [Measure.map_apply (measurable_prefixCounts n) hB]
  exact conditional_prefixCounts μ n B

/-- The actual iid increment prefix, given first hitting at `n`, has the finite
conditional excursion-word law, on every word event. -/
theorem conditional_prefixSteps (μ : PMF ℕ) (n : ℕ) (A : Set (List ℤ)) :
    (sequenceLaw μ)[|hitEvent n] {ω | prefixSteps n ω ∈ A} =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n] (stepWord ⁻¹' A) :=
  conditional_prefixCounts μ n (stepWord ⁻¹' A)

/-- The stopped word itself agrees with that prefix on the conditioning event. -/
theorem conditional_firstPassageWord (μ : PMF ℕ) (n : ℕ) (A : Set (List ℤ)) :
    (sequenceLaw μ)[|hitEvent n] {ω | firstPassageWord ω ∈ A} =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n] (stepWord ⁻¹' A) := by
  have hinter : hitEvent n ∩ {ω | firstPassageWord ω ∈ A} =
      hitEvent n ∩ {ω | prefixSteps n ω ∈ A} := by
    ext ω
    constructor
    · rintro ⟨hh, ha⟩
      refine ⟨hh, ?_⟩
      change firstPassageWord ω ∈ A at ha
      change prefixSteps n ω ∈ A
      rwa [firstPassageWord_eq_of_hit hh] at ha
    · rintro ⟨hh, ha⟩
      refine ⟨hh, ?_⟩
      change prefixSteps n ω ∈ A at ha
      change firstPassageWord ω ∈ A
      rwa [firstPassageWord_eq_of_hit hh]
  rw [← conditional_prefixSteps μ n A,
    cond_apply (measurableSet_hitEvent n), cond_apply (measurableSet_hitEvent n), hinter]

end CriticalTrees.Walk
