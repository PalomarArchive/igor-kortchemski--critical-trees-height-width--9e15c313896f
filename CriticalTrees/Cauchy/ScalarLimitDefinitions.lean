module

public import CriticalTrees.Cauchy.ScalarLimitLaplace
public import CriticalTrees.Cauchy.ScalarLimitIntegral
public import CriticalTrees.StableTrees.Scalar.WalkVector
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic

/-! # Scalar Cauchy normalization: finite identities and analytic reduction

The source `eq:cvCauchy` has the shift recorded as finding R13. This module
provides the elementary components used by `ScalarLimitProof`: the exact finite-law
Laplace formula and reduces its logarithm to the compensated increment
integral, with an error tending to zero. It also transports weak convergence
and Laplace transforms under the required deterministic change of centering.
The normalization was independently reviewed in item 10 of
`docs/references/cauchy-blueprint-audit.md`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The printed truncated-mean centering, adjusted to the source's intended
Laplace normalization `exp (lam * log lam)`. -/
noncomputable def correctedCentering (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  centering μ a n + (Real.eulerMascheroniConstant - 1) * a n

/-- The scalar walk law with an explicitly supplied centering sequence. -/
noncomputable def centeredScalarLaw (μ : PMF ℕ) (a b : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  (StableTrees.walkLaw μ n).map (fun z : ℤ => ((z : ℝ) + b n) / a n)

instance centeredScalarLaw_isProbabilityMeasure (μ : PMF ℕ) (a b : ℕ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (centeredScalarLaw μ a b n) := by
  unfold centeredScalarLaw
  infer_instance

/-- Finite iid Laplace formula for the convolution walk law. -/
theorem integral_walkLaw_exp (μ : PMF ℕ) (n : ℕ) (t : ℝ) :
    (∫ z : ℤ, Real.exp (-t * (z : ℝ)) ∂StableTrees.walkLaw μ n) =
      stepLaplace μ t ^ n := by
  rw [StableTrees.Scalar.walkLaw_eq_map_offspring_sum,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    Finset.mul_sum, Real.exp_sum]
  simpa only [stepLaplace, Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ.toMeasure)
      (fun k : ℕ => Real.exp (-t * ((k : ℝ) - 1))))

/-- Exact Laplace transform, before taking a limit. -/
theorem integral_centeredScalarLaw_exp (μ : PMF ℕ) (a b : ℕ → ℝ) (n : ℕ) (lam : ℝ) :
    (∫ z, Real.exp (-lam * z) ∂centeredScalarLaw μ a b n) =
      Real.exp (-lam * b n / a n) * stepLaplace μ (lam / a n) ^ n := by
  rw [centeredScalarLaw, integral_map (measurable_of_countable _).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun z : ℝ => Real.exp (-lam * z))
      ((StableTrees.walkLaw μ n).map (fun z : ℤ => ((z : ℝ) + b n) / a n)))]
  have heq (z : ℤ) : Real.exp (-lam * (((z : ℝ) + b n) / a n)) =
      Real.exp (-lam * b n / a n) * Real.exp (-(lam / a n) * (z : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_walkLaw_exp]

/-- Exact logarithmic form; positivity ensures that totalized logarithms do
not conceal any integrability or sign convention. -/
theorem log_integral_centeredScalarLaw_exp (μ : PMF ℕ) (a b : ℕ → ℝ)
    (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam / a n) :
    Real.log (∫ z, Real.exp (-lam * z) ∂centeredScalarLaw μ a b n) =
      (n : ℝ) * Real.log (stepLaplace μ (lam / a n)) - lam * b n / a n := by
  rw [integral_centeredScalarLaw_exp,
    Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ (stepLaplace_pos μ hlam).ne'),
    Real.log_exp, Real.log_pow]
  ring

/-- The compensated increment expression whose limit is the remaining
regular-variation problem. The absolute-value truncation exactly matches the
definition of `centering`. -/
noncomputable def scalarLaplaceResidual (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  (n : ℝ) * ∫ k : ℕ, (Real.exp (-(lam / a n) * ((k : ℝ) - 1)) - 1 +
    (lam / a n) * (if |(k : ℝ) - 1| ≤ a n then (k : ℝ) - 1 else 0)) ∂μ.toMeasure

/-- Finite compensated-integral identity with the sign of `b n` explicit. -/
theorem scalarLaplaceResidual_eq (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (a : ℕ → ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam / a n) :
    scalarLaplaceResidual μ a n lam =
      (n : ℝ) * (stepLaplace μ (lam / a n) - 1) - lam * centering μ a n / a n := by
  have hs := (Law.integrable_natCast_of_critical μ hm).sub (integrable_const 1)
  have hi : Integrable (fun k : ℕ =>
      if |(k : ℝ) - 1| ≤ a n then (k : ℝ) - 1 else 0) μ.toMeasure := by
    convert hs.indicator ((Set.to_countable
      {k : ℕ | |(k : ℝ) - 1| ≤ a n}).measurableSet) using 1
    funext k
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.sub_apply]
  have he : Integrable (fun k : ℕ => Real.exp (-(lam / a n) * ((k : ℝ) - 1)) - 1)
      μ.toMeasure := (integrable_stepLaplace μ hlam).sub (integrable_const 1)
  rw [scalarLaplaceResidual,
    integral_add he (hi.const_mul (lam / a n)),
    integral_sub (integrable_stepLaplace μ hlam) (integrable_const 1),
    integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, centering, stepLaplace]
  ring

/-- Unconditional analytic progress toward the scalar limit: the actual
log-Laplace transform differs from the compensated residual by `o(1)`. This
does not assume convergence of that residual or existence of a limit law. -/
theorem scalar_logLaplace_sub_residual_tendsto_zero (μ : PMF ℕ)
    (hμ : IsLocalCauchy μ) {a : ℕ → ℝ} (ha : IsStepQuantile μ a)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ =>
      Real.log (∫ z, Real.exp (-lam * z) ∂centeredScalarLaw μ a (centering μ a) n) -
        scalarLaplaceResidual μ a n lam) atTop (𝓝 0) := by
  apply (stepLaplace_log_linear_error μ hμ ha hlam).congr'
  filter_upwards [(ha.tendsto_atTop hμ).eventually_gt_atTop 0] with n han
  have ht : 0 ≤ lam / a n := div_nonneg hlam.le han.le
  rw [log_integral_centeredScalarLaw_exp μ a (centering μ a) n ht,
    scalarLaplaceResidual_eq μ hμ.1 a n ht]
  ring

/-- The correction is exactly translation by `gamma - 1`, whenever the
normalizer is nonzero. No assertion is made at the finitely many possible
zero normalizers allowed by `IsStepQuantile`. -/
theorem corrected_scalarLaw_eq_map (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) (han : a n ≠ 0) :
    centeredScalarLaw μ a (correctedCentering μ a) n =
      (centeredScalarLaw μ a (centering μ a) n).map
        (fun z => z + (Real.eulerMascheroniConstant - 1)) := by
  rw [centeredScalarLaw, centeredScalarLaw,
    Measure.map_map (by fun_prop) (measurable_of_countable _)]
  congr 1
  funext z
  dsimp [Function.comp_def, correctedCentering]
  field_simp
  ring

/-- Exact change in the Laplace transform under translation. -/
theorem integral_exp_map_add (ν : Measure ℝ) (c lam : ℝ) :
    (∫ z, Real.exp (-lam * z) ∂ν.map (fun z => z + c)) =
      Real.exp (-lam * c) * ∫ z, Real.exp (-lam * z) ∂ν := by
  rw [integral_map (by fun_prop : AEMeasurable (fun z : ℝ => z + c) ν)
    (by fun_prop : AEStronglyMeasurable (fun z : ℝ => Real.exp (-lam * z))
      (ν.map (fun z => z + c)))]
  simp_rw [mul_add, Real.exp_add]
  rw [integral_mul_const, mul_comm]

/-- The R13 shift changes the Laplace normalization as claimed. This is a
transport lemma, conditional only on the stated Laplace transform of `ν`. -/
theorem corrected_laplace_normalization (ν : Measure ℝ)
    (hν : ∀ lam : ℝ, 0 < lam → (∫ z, Real.exp (-lam * z) ∂ν) =
      Real.exp (lam * Real.log lam + (Real.eulerMascheroniConstant - 1) * lam)) :
    ∀ lam : ℝ, 0 < lam →
      (∫ z, Real.exp (-lam * z) ∂ν.map
        (fun z => z + (Real.eulerMascheroniConstant - 1))) =
          Real.exp (lam * Real.log lam) := by
  intro lam hlam
  rw [integral_exp_map_add, hν lam hlam, ← Real.exp_add]
  congr 1
  ring

/-- Translation transports the bounded-continuous-function definition of weak
convergence to the corrected centering. Existence and identification of `ν`
are separate obligations. -/
theorem corrected_scalar_weak_convergence (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) (ν : Measure ℝ)
    (hw : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => ∫ z, f z ∂centeredScalarLaw μ a (centering μ a) n)
        atTop (𝓝 (∫ z, f z ∂ν))) :
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => ∫ z, f z ∂centeredScalarLaw μ a (correctedCentering μ a) n)
        atTop (𝓝 (∫ z, f z ∂ν.map
          (fun z => z + (Real.eulerMascheroniConstant - 1)))) := by
  intro f
  let g : BoundedContinuousFunction ℝ ℝ :=
    f.compContinuous ⟨fun z => z + (Real.eulerMascheroniConstant - 1), by fun_prop⟩
  have hlim := hw g
  have hmap (ρ : Measure ℝ) :
      (∫ z, f z ∂ρ.map (fun z => z + (Real.eulerMascheroniConstant - 1))) =
        ∫ z, g z ∂ρ := by
    rw [integral_map (by fun_prop : AEMeasurable
      (fun z : ℝ => z + (Real.eulerMascheroniConstant - 1)) ρ)
      f.continuous.aestronglyMeasurable]
    rfl
  rw [hmap]
  apply hlim.congr'
  filter_upwards [(ha.tendsto_atTop hμ).eventually_gt_atTop 0] with n han
  rw [corrected_scalarLaw_eq_map μ a n han.ne', hmap]

end CriticalTrees.Cauchy
