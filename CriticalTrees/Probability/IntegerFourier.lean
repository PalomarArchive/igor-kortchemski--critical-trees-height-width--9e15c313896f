module

public import CriticalTrees.Probability.CharacteristicGap
public import CriticalTrees.StableTrees.Scalar.WalkCF
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Fourier inversion for arbitrary integer iid sums

The law is the actual pushforward of the finite product measure. Neither
criticality nor a lower support bound is assumed.
-/

@[expose] public section

open MeasureTheory Complex Set
open scoped BigOperators

namespace CriticalTrees.Probability

noncomputable def integerIIDSumLaw (p : PMF ℤ) (n : ℕ) : Measure ℤ :=
  (Measure.pi (fun _ : Fin n => p.toMeasure)).map (fun ω => ∑ i, ω i)

instance (p : PMF ℤ) (n : ℕ) : IsProbabilityMeasure (integerIIDSumLaw p n) := by
  unfold integerIIDSumLaw
  constructor
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp

theorem integerIIDSumLaw_singleton (p : PMF ℤ) (n : ℕ) (k : ℤ) :
    integerIIDSumLaw p n {k} =
      (Measure.pi (fun _ : Fin n => p.toMeasure)) {ω | (∑ i, ω i) = k} := by
  rw [integerIIDSumLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  rfl

theorem integerIIDSumLaw_charFun (p : PMF ℤ) (n : ℕ) (t : ℝ) :
    (∫ z : ℤ, Complex.exp ((t : ℂ) * z * Complex.I) ∂integerIIDSumLaw p n) =
      integerCharFun p t ^ n := by
  rw [integerIIDSumLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have heq : (fun ω : Fin n → ℤ => Complex.exp ((t : ℂ) * (∑ i, ω i) * Complex.I)) =
      fun ω => ∏ i, Complex.exp ((t : ℂ) * ω i * Complex.I) := by
    funext ω
    rw [← Complex.exp_sum]
    congr 1
    simp [Finset.mul_sum, Finset.sum_mul]
  rw [heq]
  simpa [integerCharFun] using (integral_fintype_prod_eq_pow (ι := Fin n)
    (μ := p.toMeasure) (fun z : ℤ => Complex.exp ((t : ℂ) * z * Complex.I)))

theorem integer_measure_fourier (ν : Measure ℤ) [IsProbabilityMeasure ν] (k : ℤ) :
    ((ν {k}).toReal : ℂ) = (1 / (2 * Real.pi)) *
      ∫ t in (-Real.pi)..Real.pi,
        (∫ z : ℤ, Complex.exp ((t : ℂ) * z * Complex.I) ∂ν) *
          Complex.exp (-((t : ℂ) * k * Complex.I)) := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hswap :
      (∫ t in Ioc (-Real.pi) Real.pi,
        (∫ z : ℤ, Complex.exp ((t : ℂ) * z * Complex.I) ∂ν) *
          Complex.exp (-((t : ℂ) * k * Complex.I))) =
      ∫ z : ℤ, ∫ t in Ioc (-Real.pi) Real.pi,
        Complex.exp ((t : ℂ) * (z - k) * Complex.I) ∂volume ∂ν := by
    simp_rw [← integral_mul_const]
    have hprod : ∀ (t : ℝ) (z : ℤ),
        Complex.exp ((t : ℂ) * z * Complex.I) *
          Complex.exp (-((t : ℂ) * k * Complex.I)) =
        Complex.exp ((t : ℂ) * (z - k) * Complex.I) := by
      intro t z
      rw [← Complex.exp_add]
      congr 1
      ring
    simp_rw [hprod]
    apply integral_integral_swap
    apply Integrable.of_bound (C := 1)
    · apply Measurable.aestronglyMeasurable
      apply measurable_from_prod_countable_left
      intro z
      fun_prop
    · refine Filter.Eventually.of_forall ?_
      rintro ⟨t, z⟩
      dsimp
      simp [Complex.norm_exp]
  rw [hswap]
  have hinner : ∀ z : ℤ,
      (∫ t in Ioc (-Real.pi) Real.pi,
        Complex.exp ((t : ℂ) * (z - k) * Complex.I)) =
      ({k} : Set ℤ).indicator (fun _ => ((2 * Real.pi : ℝ) : ℂ)) z := by
    intro z
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have h := StableTrees.Scalar.intervalIntegral_cexp_int_mul_I (z - k)
    push_cast at h
    rw [h]
    by_cases hz : z = k
    · simp [hz]
    · simp [hz, sub_eq_zero]
  simp_rw [hinner]
  rw [integral_indicator_const _ (measurableSet_singleton k), Complex.real_smul]
  push_cast
  field_simp
  rfl

theorem iid_sum_fourier (p : PMF ℤ) (n : ℕ) (k : ℤ) :
    (((Measure.pi (fun _ : Fin n => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal : ℂ) =
      (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi,
        integerCharFun p t ^ n * Complex.exp (-((t : ℂ) * k * Complex.I)) := by
  rw [← integerIIDSumLaw_singleton, integer_measure_fourier]
  simp_rw [integerIIDSumLaw_charFun]

end CriticalTrees.Probability
