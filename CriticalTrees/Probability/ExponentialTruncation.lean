module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

/-! # Exponential estimates for bounded-above increments

The quadratic exponential majorant is blueprint (9). It holds for all real
`z ≤ y`, including negative `z`; no lower bound is needed for this inequality.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Probability

/-- Integral remainder of the real exponential, with a fixed integration interval. -/
theorem exp_eq_linear_add_integral (c : ℝ) :
    Real.exp c = 1 + c + c ^ 2 * ∫ u : ℝ in 0..1, (1 - u) * Real.exp (c * u) := by
  have hd (u : ℝ) : HasDerivAt
      (fun u : ℝ => Real.exp (c * u) * (1 + c * (1 - u)))
      (c ^ 2 * ((1 - u) * Real.exp (c * u))) u := by
    have h := (((hasDerivAt_id u).const_mul c).exp.mul
      ((hasDerivAt_const u 1).add (((hasDerivAt_const u 1).sub (hasDerivAt_id u)).const_mul c)))
    change HasDerivAt (fun u : ℝ => Real.exp (c * u) * (1 + c * (1 - u))) _ u at h
    exact h.congr_deriv (by dsimp; ring)
  have hi : IntervalIntegrable (fun u : ℝ => c ^ 2 * ((1 - u) * Real.exp (c * u)))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  rw [intervalIntegral.integral_const_mul] at h
  simp only [mul_one, sub_self, mul_zero, add_zero, Real.exp_zero, sub_zero, one_mul] at h
  linarith

/-- Blueprint (9), valid also for negative increments. -/
theorem exp_le_quadratic_of_le {t y z : ℝ} (ht : 0 ≤ t) (hy : 0 < y) (hz : z ≤ y) :
    Real.exp (t * z) ≤
      1 + t * z + z ^ 2 / y ^ 2 * (Real.exp (t * y) - 1 - t * y) := by
  have hi (c : ℝ) : IntervalIntegrable (fun u : ℝ => (1 - u) * Real.exp (c * u))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hmono : (∫ u : ℝ in 0..1, (1 - u) * Real.exp (t * z * u)) ≤
      ∫ u : ℝ in 0..1, (1 - u) * Real.exp (t * y * u) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hi _) (hi _)
    intro u hu
    apply mul_le_mul_of_nonneg_left _ (by linarith [hu.2])
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz ht) hu.1)
  have hzexp := exp_eq_linear_add_integral (t * z)
  have hyexp := exp_eq_linear_add_integral (t * y)
  have halg : z ^ 2 / y ^ 2 * (Real.exp (t * y) - 1 - t * y) =
      (t * z) ^ 2 * ∫ u : ℝ in 0..1, (1 - u) * Real.exp (t * y * u) := by
    rw [hyexp]
    field_simp
    ring
  rw [halg, hzexp]
  gcongr

/-- An upper bound alone suffices for integrability of the positive exponential. -/
theorem integrable_exp_mul_of_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {X : Ω → ℝ} (hX : Measurable X)
    {t y : ℝ} (ht : 0 ≤ t) (hupper : ∀ ω, X ω ≤ y) :
    Integrable (fun ω => Real.exp (t * X ω)) ν := by
  apply Integrable.of_bound (by fun_prop) (Real.exp (t * y))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hupper ω) ht)

/-- The one-increment estimate preceding blueprint (10). -/
theorem integral_exp_mul_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {X : Ω → ℝ} (hX : Measurable X)
    (hXi : Integrable X ν) (hX2 : Integrable (fun ω => X ω ^ 2) ν)
    {t y : ℝ} (ht : 0 ≤ t) (hy : 0 < y) (hupper : ∀ ω, X ω ≤ y) :
    (∫ ω, Real.exp (t * X ω) ∂ν) ≤
      Real.exp (t * (∫ ω, X ω ∂ν) + (∫ ω, X ω ^ 2 ∂ν) / y ^ 2 * Real.exp (t * y)) := by
  have hmajor (ω : Ω) : Real.exp (t * X ω) ≤
      1 + t * X ω + X ω ^ 2 / y ^ 2 * Real.exp (t * y) := by
    apply (exp_le_quadratic_of_le ht hy (hupper ω)).trans
    have hh : Real.exp (t * y) - 1 - t * y ≤ Real.exp (t * y) := by
      nlinarith [mul_nonneg ht hy.le]
    gcongr
  have hi := integral_mono (integrable_exp_mul_of_le ν hX ht hupper)
    (((integrable_const 1).add (hXi.const_mul t)).add
      ((hX2.div_const (y ^ 2)).mul_const (Real.exp (t * y)))) hmajor
  simp only [Pi.add_apply] at hi
  have hA : Integrable (fun ω => 1 + t * X ω) ν := (integrable_const 1).add (hXi.const_mul t)
  rw [integral_add hA
    ((hX2.div_const (y ^ 2)).mul_const (Real.exp (t * y))),
    integral_add (integrable_const 1) (hXi.const_mul t)] at hi
  simp only [integral_const, integral_const_mul, integral_mul_const,
    integral_div, probReal_univ, smul_eq_mul, one_mul] at hi
  have he := Real.add_one_le_exp (t * (∫ ω, X ω ∂ν) +
      (∫ ω, X ω ^ 2 ∂ν) / y ^ 2 * Real.exp (t * y))
  linarith

/-- Exact product formula for finite iid exponential moments. -/
theorem integral_exp_sum_eq_pow {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SigmaFinite ν] (X : Ω → ℝ) (m : ℕ) (t : ℝ) :
    (∫ ω : Fin m → Ω, Real.exp (t * ∑ i, X (ω i))
      ∂(Measure.pi fun _ : Fin m => ν)) = (∫ z, Real.exp (t * X z) ∂ν) ^ m := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  simpa using integral_fintype_prod_eq_pow (ι := Fin m) (μ := ν)
    (fun z => Real.exp (t * X z))

/-- Finite-product Chernoff estimate for bounded-above iid increments. -/
theorem measure_sum_ge_le_exp {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {X : Ω → ℝ} (hX : Measurable X)
    (hXi : Integrable X ν) (hX2 : Integrable (fun ω => X ω ^ 2) ν)
    {t y : ℝ} (ht : 0 ≤ t) (hy : 0 < y) (hupper : ∀ ω, X ω ≤ y)
    (m : ℕ) (s : ℝ) :
    ((Measure.pi fun _ : Fin m => ν) {ω | s ≤ ∑ i, X (ω i)}).toReal ≤
      Real.exp (-t * s + (m : ℝ) *
        (t * (∫ ω, X ω ∂ν) + (∫ ω, X ω ^ 2 ∂ν) / y ^ 2 * Real.exp (t * y))) := by
  have hm : Measurable (fun ω : Fin m → Ω => ∑ i, X (ω i)) := by fun_prop
  have hub (ω : Fin m → Ω) : ∑ i, X (ω i) ≤ (m : ℝ) * y := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hupper (ω i))
  have hi := integrable_exp_mul_of_le (Measure.pi fun _ : Fin m => ν) hm ht hub
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := fun ω : Fin m → Ω =>
    ∑ i, X (ω i)) s ht hi
  change ((Measure.pi fun _ : Fin m => ν) _).toReal ≤ _ at h
  rw [ProbabilityTheory.mgf, integral_exp_sum_eq_pow] at h
  have hp := pow_le_pow_left₀ (integral_nonneg (fun ω => (Real.exp_pos _).le))
    (integral_exp_mul_le ν hX hXi hX2 ht hy hupper) m
  apply (h.trans (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)).trans_eq
  rw [← Real.exp_nat_mul, ← Real.exp_add]

end CriticalTrees.Probability
