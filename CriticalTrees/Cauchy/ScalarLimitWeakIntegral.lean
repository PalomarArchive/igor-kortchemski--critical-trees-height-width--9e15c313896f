module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Passing unbounded continuous integrals through weak convergence

A uniform second-moment bound permits truncation by bounded continuous
functions. Measures may vary; no common underlying probability space is used.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Cauchy

private theorem integrable_nonneg_of_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) (hfn : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ 2) ν) : Integrable f ν := by
  apply ((integrable_const 1).add hi).mono' hf.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hfn x)]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x - 1 / 2)]

/-- A second-moment bound survives weak convergence, including integrability
of the limiting square. Only an eventual bound on the approximating laws is needed. -/
theorem weak_limit_square_integral_le {P : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hw : Tendsto P atTop (𝓝 ν))
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ᶠ n : ℕ in atTop, Integrable (fun x => f x ^ 2) (P n))
    (hb : ∀ᶠ n : ℕ in atTop, (∫ x, f x ^ 2 ∂(P n)) ≤ C) :
    Integrable (fun x => f x ^ 2) ν ∧ (∫ x, f x ^ 2 ∂ν) ≤ C := by
  have hn : ∀ᵐ x : ℝ ∂(ν : Measure ℝ), 0 ≤ f x ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have hl := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (hf.pow 2) (fun x => sq_nonneg (f x))
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hG)
  simp only [Pi.pow_apply] at hl
  have hbound : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) ≤ ENNReal.ofReal C := by
    apply hl.trans
    apply le_trans (liminf_le_limsup (f := atTop))
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [hi, hb] with n hin hbn
    rw [← ofReal_integral_eq_lintegral_ofReal hin
      (Eventually.of_forall fun x => sq_nonneg (f x))]
    exact ENNReal.ofReal_le_ofReal hbn
  have hνi : Integrable (fun x => f x ^ 2) ν :=
    ⟨(hf.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).2 (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hνi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hνi hn] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hbound

private noncomputable def clippedNonneg (f : ℝ → ℝ) (hf : Continuous f)
    (hfn : ∀ x, 0 ≤ f x) (M : ℝ) (hM : 0 < M) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (f x) M)
    (hf.min continuous_const) M (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hfn x) hM.le)]
      exact min_le_right _ _)

private theorem integral_clipping_error {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) (hfn : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ 2) ν) {C M : ℝ} (hM : 0 < M)
    (hb : (∫ x, f x ^ 2 ∂ν) ≤ C) :
    |(∫ x, f x ∂ν) - ∫ x, clippedNonneg f hf hfn M hM x ∂ν| ≤ C / M := by
  have hif := integrable_nonneg_of_sq hf hfn hi
  have hclip := (clippedNonneg f hf hfn M hM).integrable ν
  have hlo (x : ℝ) : 0 ≤ f x - min (f x) M := sub_nonneg.mpr (min_le_left _ _)
  have hhi (x : ℝ) : f x - min (f x) M ≤ f x ^ 2 / M := by
    by_cases hx : f x ≤ M
    · rw [min_eq_left hx, sub_self]
      positivity
    · rw [min_eq_right (le_of_not_ge hx)]
      apply (le_div_iff₀ hM).2
      nlinarith [sq_nonneg (f x - M), mul_nonneg hM.le (hfn x)]
  rw [← integral_sub hif hclip,
    abs_of_nonneg (integral_nonneg (show ∀ x, 0 ≤ f x - clippedNonneg f hf hfn M hM x from hlo))]
  calc
    _ ≤ ∫ x, f x ^ 2 / M ∂ν := integral_mono (hif.sub hclip) (hi.div_const M) hhi
    _ = (∫ x, f x ^ 2 ∂ν) / M := integral_div M _
    _ ≤ C / M := div_le_div_of_nonneg_right hb hM.le

/-- Weak convergence plus an eventual uniform second-moment bound implies
convergence of the integrals of a nonnegative continuous function. -/
theorem integral_tendsto_of_weak_of_square_bound {P : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hw : Tendsto P atTop (𝓝 ν))
    {f : ℝ → ℝ} (hf : Continuous f) (hfn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ᶠ n : ℕ in atTop, Integrable (fun x => f x ^ 2) (P n))
    (hb : ∀ᶠ n : ℕ in atTop, (∫ x, f x ^ 2 ∂(P n)) ≤ C) :
    Integrable f ν ∧
      Tendsto (fun n : ℕ => ∫ x, f x ∂(P n)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨hνi, hνb⟩ := weak_limit_square_integral_le hw hf hC hi hb
  refine ⟨integrable_nonneg_of_sq hf hfn hνi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let M := 1 + 4 * C / ε
  have hM : 0 < M := by dsimp [M]; positivity
  have hCM : C / M < ε / 4 := by
    apply (div_lt_iff₀ hM).2
    dsimp [M]
    field_simp
    nlinarith
  let g := clippedNonneg f hf hfn M hM
  have hgw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw) g
  have hgε := (Metric.tendsto_nhds.mp hgw) (ε / 2) (by positivity)
  filter_upwards [hi, hb, hgε] with n hin hbn hgn
  have he1 := integral_clipping_error hf hfn hin hM hbn
  have he2 := integral_clipping_error hf hfn hνi hM hνb
  rw [Real.dist_eq] at hgn ⊢
  have htri : |(∫ x, f x ∂(P n)) - ∫ x, f x ∂ν| ≤
      |(∫ x, f x ∂(P n)) - ∫ x, g x ∂(P n)| +
        |(∫ x, g x ∂(P n)) - ∫ x, g x ∂ν| +
          |(∫ x, g x ∂ν) - ∫ x, f x ∂ν| := by
    have heq : (∫ x, f x ∂(P n)) - ∫ x, f x ∂ν =
        (((∫ x, f x ∂(P n)) - ∫ x, g x ∂(P n)) +
          ((∫ x, g x ∂(P n)) - ∫ x, g x ∂ν)) +
            ((∫ x, g x ∂ν) - ∫ x, f x ∂ν) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (∫ x, g x ∂ν)] at htri
  linarith

end CriticalTrees.Cauchy
