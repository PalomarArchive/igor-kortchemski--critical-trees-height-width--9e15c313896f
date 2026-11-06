module

public import CriticalTrees.Cauchy.LocalBridgeExpectation
public import CriticalTrees.Cauchy.LocalBridgeMarkBounds
import Mathlib.Tactic

/-! # Retaining only samples with no other large increment -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- Removing unconditioned retained samples with a large increment has a
vanishing effect on the normalized completion mass. -/
theorem retained_completion_weight_integral_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ =>
      (∫ ω : Fin (n - 1) → ℕ,
        (retainedBelow (n - 1) (centering μ a n / 64)).indicator
          (bridgeCompletionWeight μ (n - 1) (centering μ a n / 64)) ω
        ∂(Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)) /
          (μ (⌈centering μ a n⌉₊ + 1)).toReal) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbound⟩ := completion_weight_bounded μ hμ ha
  let P (n : ℕ) := Measure.pi fun _ : Fin (n - 1) => μ.toMeasure
  let f (n : ℕ) (ω : Fin (n - 1) → ℕ) :=
    bridgeCompletionWeight μ (n - 1) (centering μ a n / 64) ω /
      (μ (⌈centering μ a n⌉₊ + 1)).toReal
  let B (n : ℕ) : Set (Fin (n - 1) → ℕ) :=
    {ω | ∃ i, centering μ a n / 64 < (ω i : ℝ) - 1}
  let D (n : ℕ) : ℝ := ∫ ω, (B n).indicator (f n) ω ∂P n
  have hf0 (n : ℕ) (ω : Fin (n - 1) → ℕ) : 0 ≤ f n ω :=
    div_nonneg (bridgeCompletionWeight_nonneg _ _ _ _) ENNReal.toReal_nonneg
  have hmax : Tendsto (fun n => C * (P n).real (B n)) atTop (𝓝 0) := by
    have h := (maximum_step_probability_tendsto_zero μ hμ ha
      (by norm_num : (0 : ℝ) < 1 / 64)).const_mul C
    simpa only [P, B, Measure.real, one_div, one_mul, mul_comm, div_eq_mul_inv, mul_zero] using h
  have hD : Tendsto D atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (fun ω => by
      dsimp [D]
      by_cases hω : ω ∈ B n
      · rw [Set.indicator_of_mem hω]
        exact hf0 n ω
      · rw [Set.indicator_of_notMem hω])) _ hmax
    filter_upwards [hbound] with n hn
    have hfi : Integrable (f n) (P n) := Integrable.of_bound
      (measurable_of_countable _).aestronglyMeasurable C (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n ω)]
        exact hn ω)
    have hh := integral_mono (hfi.indicator (Set.to_countable (B n)).measurableSet)
      ((integrable_const C).indicator (Set.to_countable (B n)).measurableSet)
      (show ∀ ω, (B n).indicator (f n) ω ≤ (B n).indicator (fun _ => C) ω from
        fun ω => Set.indicator_le_indicator (hn ω))
    change D n ≤ _ at hh
    apply hh.trans_eq
    rw [integral_indicator_const C (Set.to_countable (B n)).measurableSet]
    simp only [smul_eq_mul, mul_comm]
  have hJ := completion_weight_integral_tendsto μ hμ ha
  have hmain := hJ.sub hD
  simp only [sub_zero] at hmain
  apply hmain.congr'
  filter_upwards [hbound] with n hn
  have hfi : Integrable (f n) (P n) := Integrable.of_bound
    (measurable_of_countable _).aestronglyMeasurable C (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n ω)]
      exact hn ω)
  have hR : retainedBelow (n - 1) (centering μ a n / 64) = (B n)ᶜ := by
    ext ω
    simp only [retainedBelow, B, mem_ofPred_eq, mem_compl_iff, not_exists, not_lt]
  have heq :
      (∫ ω, (retainedBelow (n - 1) (centering μ a n / 64)).indicator (f n) ω ∂P n) =
        (∫ ω, f n ω ∂P n) - D n := by
    rw [hR, integral_indicator (Set.to_countable _).measurableSet,
      setIntegral_compl (Set.to_countable _).measurableSet hfi]
    dsimp only [D]
    rw [integral_indicator (Set.to_countable _).measurableSet]
  have hdiv :
      (∫ ω : Fin (n - 1) → ℕ,
        (retainedBelow (n - 1) (centering μ a n / 64)).indicator
          (bridgeCompletionWeight μ (n - 1) (centering μ a n / 64)) ω ∂P n) /
          (μ (⌈centering μ a n⌉₊ + 1)).toReal =
      ∫ ω, (retainedBelow (n - 1) (centering μ a n / 64)).indicator (f n) ω ∂P n := by
    rw [← integral_div]
    congr 1
    funext ω
    by_cases hω : ω ∈ retainedBelow (n - 1) (centering μ a n / 64)
    · simp only [Set.indicator_of_mem hω, f]
    · simp only [Set.indicator_of_notMem hω, zero_div]
  rw [hdiv, heq]
  dsimp only [f]
  rw [integral_div]

end CriticalTrees.Cauchy
