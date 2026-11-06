module

public import CriticalTrees.Cauchy.ScalarLimitTightness
public import CriticalTrees.Cauchy.ScalarLimitConvergence
public import CriticalTrees.Cauchy.ScalarLimitWeakIntegral
public import CriticalTrees.Cauchy.ScalarLimitUniqueness
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic

/-! # Scalar Cauchy convergence with both centering conventions

The source `eq:cvCauchy` is corrected according to finding R13. Tightness,
Laplace convergence, passage to a weak subsequential limit, and uniqueness
give the printed-centering limit. Translation gives the intended source
Laplace normalization with the corrected centering.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Cauchy

noncomputable def scalarProbabilityLaw (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨centeredScalarLaw μ a (centering μ a) n, inferInstance⟩

theorem integrable_centeredScalarLaw_exp (μ : PMF ℕ) (a b : ℕ → ℝ) (n : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam / a n) :
    Integrable (fun z : ℝ => Real.exp (-lam * z)) (centeredScalarLaw μ a b n) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_centeredScalarLaw_exp]
  exact (mul_pos (Real.exp_pos _) (pow_pos (stepLaplace_pos μ hlam) _)).ne'

/-- Every weak subsequential limit has all the prescribed finite Laplace transforms. -/
theorem scalar_subsequence_laplace (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {ν : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun n => scalarProbabilityLaw μ a (u n)) atTop (𝓝 ν)) :
    ∀ lam : ℝ, 0 < lam →
      Integrable (fun z : ℝ => Real.exp (-lam * z)) (ν : Measure ℝ) ∧
        (∫ z, Real.exp (-lam * z) ∂ν) =
          Real.exp (lam * Real.log lam + (Real.eulerMascheroniConstant - 1) * lam) := by
  intro lam hlam
  let C := Real.exp ((2 * lam) * Real.log (2 * lam) +
    (Real.eulerMascheroniConstant - 1) * (2 * lam)) + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLT2 := (scalar_laplace_tendsto μ hμ ha (show 0 < 2 * lam by positivity)).comp hu
  have hsquare : (fun z : ℝ => Real.exp (-lam * z) ^ 2) =
      (fun z : ℝ => Real.exp (-(2 * lam) * z)) := by
    funext z
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hi : ∀ᶠ n : ℕ in atTop,
      Integrable (fun z : ℝ => Real.exp (-lam * z) ^ 2) (scalarProbabilityLaw μ a (u n)) := by
    filter_upwards [(ha.tendsto_atTop hμ).comp hu |>.eventually_gt_atTop 0] with n han
    rw [hsquare]
    exact integrable_centeredScalarLaw_exp μ a (centering μ a) (u n)
      (div_nonneg (by positivity) han.le)
  have hb : ∀ᶠ n : ℕ in atTop,
      (∫ z, Real.exp (-lam * z) ^ 2 ∂(scalarProbabilityLaw μ a (u n))) ≤ C := by
    have hh := hLT2.eventually (Iio_mem_nhds (show
      Real.exp ((2 * lam) * Real.log (2 * lam) +
        (Real.eulerMascheroniConstant - 1) * (2 * lam)) < C by dsimp [C]; linarith))
    filter_upwards [hh] with n hn
    rw [hsquare]
    exact hn.le
  obtain ⟨hνi, hνlim⟩ := integral_tendsto_of_weak_of_square_bound hw
    (by fun_prop : Continuous (fun z : ℝ => Real.exp (-lam * z)))
    (fun z => (Real.exp_pos _).le) hC hi hb
  exact ⟨hνi, tendsto_nhds_unique hνlim ((scalar_laplace_tendsto μ hμ ha hlam).comp hu)⟩

private theorem scalar_probability_compact (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    IsCompact (closure (Set.range (scalarProbabilityLaw μ a))) := by
  apply isCompact_closure_of_isTightMeasureSet
  change IsTightMeasureSet ((fun P : ProbabilityMeasure ℝ => (P : Measure ℝ)) ''
    Set.range (scalarProbabilityLaw μ a))
  rw [← Set.range_comp]
  exact scalar_laws_tight μ hμ ha

/-- Corrected form of `eq:cvCauchy` for the exact printed truncated centering. -/
theorem cauchy_scalar_limit (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ lam : ℝ, 0 < lam →
        ∫ z, Real.exp (-lam * z) ∂ν =
          Real.exp (lam * Real.log lam + (Real.eulerMascheroniConstant - 1) * lam)) ∧
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n : ℕ => ∫ x, f x ∂((StableTrees.walkLaw μ n).map
          (fun z : ℤ => ((z : ℝ) + centering μ a n) / a n))) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hc := scalar_probability_compact μ hμ ha
  obtain ⟨ν, _, u, hu, hν⟩ := hc.tendsto_subseq
    (fun n => subset_closure (show scalarProbabilityLaw μ a n ∈ Set.range (scalarProbabilityLaw μ a)
      from ⟨n, rfl⟩))
  have hνLT := scalar_subsequence_laplace μ hμ ha hu.tendsto_atTop hν
  have hw : Tendsto (scalarProbabilityLaw μ a) atTop (𝓝 ν) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ν', _, ms, hms, hν'⟩ := hc.tendsto_subseq
      (fun n => subset_closure (show scalarProbabilityLaw μ a (ns n) ∈
        Set.range (scalarProbabilityLaw μ a) from ⟨ns n, rfl⟩))
    have hν'LT := scalar_subsequence_laplace μ hμ ha (hns.comp hms.tendsto_atTop) hν'
    have heq : (ν' : Measure ℝ) = (ν : Measure ℝ) := measure_eq_of_laplace_eq
      (fun lam hlam => (hν'LT lam hlam).1) (fun lam hlam => (hνLT lam hlam).1)
      (fun lam hlam => (hν'LT lam hlam).2.trans (hνLT lam hlam).2.symm)
    have hprob : ν' = ν := by
      apply Subtype.ext
      exact heq
    rw [hprob] at hν'
    exact ⟨ms, hν'⟩
  refine ⟨ν, inferInstance, fun lam hlam => (hνLT lam hlam).2, ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw

/-- The source's intended Laplace normalization, with the correspondingly
corrected centering `b n + (gamma - 1) a n`. -/
theorem cauchy_scalar_limit_correctedCentering (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ lam : ℝ, 0 < lam → ∫ z, Real.exp (-lam * z) ∂ν = Real.exp (lam * Real.log lam)) ∧
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n : ℕ => ∫ x, f x ∂((StableTrees.walkLaw μ n).map
          (fun z : ℤ => ((z : ℝ) + (centering μ a n +
            (Real.eulerMascheroniConstant - 1) * a n)) / a n)))
          atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨ν, hν, hLT, hw⟩ := cauchy_scalar_limit μ hμ ha
  let : IsProbabilityMeasure ν := hν
  refine ⟨ν.map (fun z => z + (Real.eulerMascheroniConstant - 1)),
    inferInstance, corrected_laplace_normalization ν hLT, ?_⟩
  exact corrected_scalar_weak_convergence μ hμ ha ν hw

end CriticalTrees.Cauchy
