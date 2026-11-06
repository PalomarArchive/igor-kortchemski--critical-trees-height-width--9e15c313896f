module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-! # Uniqueness from finite Laplace transforms on the positive half-line

Analytic continuation is used only to identify measures, after the Laplace
limit calculation. No characteristic-function convergence theorem is used.
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory Complex
open Real
open scoped Topology

namespace CriticalTrees.Cauchy

private noncomputable def boundaryApproach (n : ℕ) : ℝ := -((n : ℝ) + 1)⁻¹

private theorem boundaryApproach_neg (n : ℕ) : boundaryApproach n < 0 := by
  unfold boundaryApproach
  exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))

private theorem boundaryApproach_ge (n : ℕ) : -1 ≤ boundaryApproach n := by
  unfold boundaryApproach
  have hh : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

private theorem boundaryApproach_tendsto : Tendsto boundaryApproach atTop (𝓝 0) := by
  have hh := (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))).neg
  change Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ))
  simpa only [neg_zero, Function.comp_def] using hh

private theorem complexMGF_tendsto_boundary (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hi : Integrable (fun x : ℝ => Real.exp (-x)) ν) {w : ℂ} (hw : w.re = 0) :
    Tendsto (fun n : ℕ => complexMGF id ν ((boundaryApproach n : ℂ) + w)) atTop
      (𝓝 (complexMGF id ν w)) := by
  unfold complexMGF
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => Real.exp (-x) + 1)
  · intro n
    fun_prop
  · exact hi.add (integrable_const 1)
  · intro n
    filter_upwards [] with x
    simp only [id_eq, Complex.norm_exp, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, hw, add_zero, mul_zero, sub_zero]
    by_cases hx : 0 ≤ x
    · have he : Real.exp (boundaryApproach n * x) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (boundaryApproach_neg n).le hx)
      linarith [Real.exp_pos (-x)]
    · have he : boundaryApproach n * x ≤ -x := by
        have hh := mul_le_mul_of_nonpos_right (boundaryApproach_ge n) (le_of_not_ge hx)
        nlinarith
      linarith [Real.exp_le_exp.mpr he]
  · filter_upwards [] with x
    have hh := (((Complex.continuous_ofReal.tendsto 0).comp boundaryApproach_tendsto).add_const w).mul_const (x : ℂ)
    simp only [Complex.ofReal_zero, zero_add, Function.comp_def] at hh
    have he := Complex.continuous_exp.tendsto (w * (x : ℂ))
    simpa only [Complex.ofReal_zero, zero_add, id_eq, Function.comp_def] using he.comp hh

/-- Probability measures with finite, equal Laplace transforms for all
positive real arguments coincide. -/
theorem measure_eq_of_laplace_eq {ν ν' : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hi : ∀ lam : ℝ, 0 < lam → Integrable (fun x : ℝ => Real.exp (-lam * x)) ν)
    (hi' : ∀ lam : ℝ, 0 < lam → Integrable (fun x : ℝ => Real.exp (-lam * x)) ν')
    (heq : ∀ lam : ℝ, 0 < lam →
      (∫ x, Real.exp (-lam * x) ∂ν) = ∫ x, Real.exp (-lam * x) ∂ν') : ν = ν' := by
  have hdom (ρ : Measure ℝ)
      (hρ : ∀ lam : ℝ, 0 < lam → Integrable (fun x : ℝ => Real.exp (-lam * x)) ρ) :
      Iio (0 : ℝ) ⊆ interior (integrableExpSet id ρ) := by
    apply interior_maximal _ isOpen_Iio
    intro t ht
    change t < 0 at ht
    change Integrable (fun x : ℝ => Real.exp (t * id x)) ρ
    simpa only [neg_neg, id_eq] using hρ (-t) (by linarith : 0 < -t)
  have hA : AnalyticOnNhd ℂ (complexMGF id ν) {z : ℂ | z.re < 0} :=
    analyticOnNhd_complexMGF.mono (fun z hz => hdom ν hi hz)
  have hA' : AnalyticOnNhd ℂ (complexMGF id ν') {z : ℂ | z.re < 0} :=
    analyticOnNhd_complexMGF.mono (fun z hz => hdom ν' hi' hz)
  have hreal (t : ℝ) (ht : t < 0) : complexMGF id ν t = complexMGF id ν' t := by
    rw [complexMGF_ofReal, complexMGF_ofReal]
    apply congrArg (fun y : ℝ => (y : ℂ))
    have hh := heq (-t) (by linarith : 0 < -t)
    simpa only [neg_neg, mgf, id_eq] using hh
  have hf : ∃ᶠ z : ℂ in 𝓝[≠] (-1 : ℂ), complexMGF id ν z = complexMGF id ν' z := by
    have hr : ∃ᶠ t : ℝ in 𝓝[≠] (-1 : ℝ), complexMGF id ν t = complexMGF id ν' t := by
      apply Filter.Eventually.frequently
      filter_upwards [(eventually_lt_nhds (show (-1 : ℝ) < 0 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with t ht
      exact hreal t ht
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨ts, ht, he⟩ := hr
    refine ⟨fun n => (ts n : ℂ), ?_, he⟩
    rw [tendsto_nhdsWithin_iff] at ht ⊢
    constructor
    · simpa only [Complex.ofReal_neg, Complex.ofReal_one, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp ht.1
    · filter_upwards [ht.2] with n hn
      change (ts n : ℂ) ≠ -1
      change ts n ≠ -1 at hn
      intro h
      apply hn
      exact_mod_cast h
  have hhalf : EqOn (complexMGF id ν) (complexMGF id ν') {z : ℂ | z.re < 0} := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hA hA'
      ((convex_Iio (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
      (z₀ := (-1 : ℂ)) (by norm_num) hf
  have hboundary (w : ℂ) (hw : w.re = 0) : complexMGF id ν w = complexMGF id ν' w := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (complexMGF_tendsto_boundary ν (by simpa using hi 1 zero_lt_one) hw)
      (complexMGF_tendsto_boundary ν' (by simpa using hi' 1 zero_lt_one) hw)
    apply Eventually.of_forall
    intro n
    apply hhalf
    change ((boundaryApproach n : ℂ) + w).re < 0
    simpa only [Complex.add_re, Complex.ofReal_re, hw, add_zero] using boundaryApproach_neg n
  have inner_ne_zero (x : ℝ) (hx : x ≠ 0) : innerₗ ℝ x ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨x, inner_self_ne_zero.mpr hx⟩
  have h_cont : Continuous fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2 := continuous_inner
  apply MeasureTheory.ext_of_integral_char_eq continuous_probChar probChar_ne_one inner_ne_zero
    h_cont
  intro w
  have hh := hboundary (Multiplicative.toAdd w * I) (by simp)
  simp_rw [complexMGF, id_eq, mul_assoc, mul_comm I, ← mul_assoc] at hh
  simp only [BoundedContinuousFunction.char_apply, innerₗ_apply_apply,
    RCLike.inner_apply, conj_trivial, probChar_apply, ofReal_mul]
  exact hh

end CriticalTrees.Cauchy
