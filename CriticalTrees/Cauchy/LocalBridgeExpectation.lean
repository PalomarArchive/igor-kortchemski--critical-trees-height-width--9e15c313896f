module

public import CriticalTrees.Cauchy.LocalBridgeWeight
import Mathlib.Tactic

/-! # Convergence of the expected completion density -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

private theorem integral_deviation_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : Measurable f)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (h0 : ∀ ω, 0 ≤ f ω) (hb : ∀ ω, f ω ≤ C)
    (T : Set Ω) (hT : MeasurableSet T) (hg : ∀ ω ∈ T, |f ω - 1| ≤ ε) :
    |(∫ ω, f ω ∂ν) - 1| ≤ ε + (C + 1) * ν.real Tᶜ := by
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hb ω)
  have hdi : Integrable (fun ω => f ω - 1) ν := hfi.sub (integrable_const 1)
  have hmi : Integrable (fun ω => ε + (C + 1) * Tᶜ.indicator (fun _ => (1 : ℝ)) ω) ν :=
    (integrable_const ε).add (((integrable_const 1).indicator hT.compl).const_mul (C + 1))
  have hpoint (ω : Ω) : |f ω - 1| ≤ ε + (C + 1) * Tᶜ.indicator (fun _ => (1 : ℝ)) ω := by
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_notMem (show ω ∉ Tᶜ by simpa only [mem_compl_iff, not_not] using hω)]
      simpa using hg ω hω
    · rw [Set.indicator_of_mem hω, mul_one]
      have habs : |f ω - 1| ≤ C + 1 := by
        rw [abs_le]
        constructor <;> linarith [h0 ω, hb ω]
      linarith
  have hmono := integral_mono hdi.abs hmi hpoint
  rw [integral_add (integrable_const ε)
      (((integrable_const 1).indicator hT.compl).const_mul (C + 1)),
    integral_const_mul] at hmono
  have hi1 : (∫ ω, Tᶜ.indicator (fun _ => (1 : ℝ)) ω ∂ν) = ν.real Tᶜ := by
    simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := ν) (1 : ℝ) hT.compl
  rw [hi1] at hmono
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  have hnorm := norm_integral_le_integral_norm (f := fun ω => f ω - 1) (μ := ν)
  simp only [Real.norm_eq_abs] at hnorm
  have hEq : (∫ ω, (f ω - 1) ∂ν) = (∫ ω, f ω ∂ν) - 1 := by
    rw [integral_sub hfi (integrable_const 1)]
    simp
  rw [hEq] at hnorm
  exact hnorm.trans hmono

/-- The expected marked completion mass is asymptotic to the reference atom. -/
theorem completion_weight_integral_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ =>
      (∫ ω : Fin (n - 1) → ℕ, bridgeCompletionWeight μ (n - 1) (centering μ a n / 64) ω
        ∂(Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)) /
          (μ (⌈centering μ a n⌉₊ + 1)).toReal) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbound⟩ := completion_weight_bounded μ hμ ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := min (1 / 4) (ε / (2 * (C + 18)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηhalf : η ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hηε : (C + 18) * η ≤ ε / 2 := by
    have hh := (min_le_right (1 / 4 : ℝ) (ε / (2 * (C + 18))))
    have := (le_div_iff₀ (by positivity : 0 < 2 * (C + 18))).mp hh
    change (C + 18) * min (1 / 4) (ε / (2 * (C + 18))) ≤ ε / 2
    nlinarith
  filter_upwards [hbound, completion_weight_uniform μ hμ ha hη hηhalf hη,
    completionStep_concentration μ hμ ha hη] with n hn hnu hnp
  let P := Measure.pi fun _ : Fin (n - 1) => μ.toMeasure
  let f : (Fin (n - 1) → ℕ) → ℝ := fun ω =>
    bridgeCompletionWeight μ (n - 1) (centering μ a n / 64) ω /
      (μ (⌈centering μ a n⌉₊ + 1)).toReal
  let T : Set (Fin (n - 1) → ℕ) :=
    {ω | |(completionStep n ω : ℝ) / centering μ a n - 1| ≤ η}
  have h0 (ω : Fin (n - 1) → ℕ) : 0 ≤ f ω :=
    div_nonneg (bridgeCompletionWeight_nonneg _ _ _ _) ENNReal.toReal_nonneg
  have hg (ω : Fin (n - 1) → ℕ) (hω : ω ∈ T) : |f ω - 1| ≤ 17 * η := by
    have hh := hnu ω hω
    change |f ω - 1| ≤ _ at hh
    linarith
  have hdev := integral_deviation_le P (measurable_of_countable f) hC.le
    (by positivity : 0 ≤ 17 * η) h0 hn T (Set.to_countable _).measurableSet hg
  have hcomp : P.real Tᶜ ≤ η := by
    have heq : Tᶜ = {ω | η < |(completionStep n ω : ℝ) / centering μ a n - 1|} := by
      ext ω
      simp only [T, mem_compl_iff, mem_ofPred_eq, not_le]
    rw [heq]
    exact hnp
  have hh := mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ C + 1)
  rw [Real.dist_eq]
  have heq : (∫ ω, f ω ∂P) =
      (∫ ω : Fin (n - 1) → ℕ, bridgeCompletionWeight μ (n - 1) (centering μ a n / 64) ω ∂P) /
        (μ (⌈centering μ a n⌉₊ + 1)).toReal := integral_div _ _
  rw [← heq]
  linarith

end CriticalTrees.Cauchy
