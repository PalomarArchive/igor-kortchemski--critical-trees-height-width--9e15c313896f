module

public import CriticalTrees.Cauchy.MaximalWeakLaw
import Mathlib.Tactic

/-! # Typical retained samples for local bridge counting -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- The step needed to complete the `n-1` retained increments to a bridge. -/
def completionStep (n : ℕ) (ω : Fin (n - 1) → ℕ) : ℤ :=
  -1 - walkSum ω (n - 1)

/-- The appended increment is concentrated around the drift scale. -/
theorem completionStep_concentration (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
        {ω | ε < |(completionStep n ω : ℝ) / centering μ a n - 1|}).toReal ≤ ε := by
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hw := maximal_weak_law μ hμ ha (show 0 < ε / 4 by positivity)
  have hbinv : Tendsto (fun n => (centering μ a n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hbt
  have hninv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall := (hninv.add hbinv).eventually
    (gt_mem_nhds (show (0 : ℝ) + 0 < ε / 2 by linarith))
  filter_upwards [hw, hsmall, hbt.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
    with n hn hsn hbn hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsub : {ω : Fin (n - 1) → ℕ |
      ε < |(completionStep n ω : ℝ) / centering μ a n - 1|} ⊆
      {ω | ∃ j : ℕ, j ≤ n - 1 ∧ ε / 4 * centering μ a n <
        |(walkSum ω j : ℝ) + (j : ℝ) / n * centering μ a n|} := by
    intro ω hω
    refine ⟨n - 1, le_rfl, ?_⟩
    by_contra h
    have hwalk : |(walkSum ω (n - 1) : ℝ) + ((n - 1 : ℕ) : ℝ) / n * centering μ a n| ≤
        ε / 4 * centering μ a n := le_of_not_gt h
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hwalk
    have heq : (completionStep n ω : ℝ) / centering μ a n - 1 =
        -((walkSum ω (n - 1) : ℝ) + ((n : ℝ) - 1) / n * centering μ a n) /
          centering μ a n - ((n : ℝ)⁻¹ + (centering μ a n)⁻¹) := by
      unfold completionStep
      push_cast
      field_simp
      ring
    have hmain : |(completionStep n ω : ℝ) / centering μ a n - 1| ≤
        ε / 4 + ((n : ℝ)⁻¹ + (centering μ a n)⁻¹) := by
      rw [heq]
      apply (abs_sub _ _).trans
      rw [abs_div, abs_neg, abs_of_pos hbn,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹ + (centering μ a n)⁻¹)]
      exact add_le_add ((div_le_iff₀ hbn).mpr hwalk) le_rfl
    change ε < _ at hω
    linarith
  have hprob := ENNReal.toReal_mono
    (measure_ne_top (Measure.pi fun _ : Fin (n - 1) => μ.toMeasure) _) (measure_mono hsub)
  exact (hprob.trans (hn (n - 1) (by omega))).trans (by linarith)

/-- A union bound for the maximum of a retained iid sample. -/
theorem maximum_step_probability_le (μ : PMF ℕ) (m : ℕ) (y : ℝ) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ∃ i : Fin m, y < (ω i : ℝ) - 1}).toReal ≤ (m : ℝ) * stepTail μ y := by
  let P := Measure.pi fun _ : Fin m => μ.toMeasure
  let E : Fin m → Set (Fin m → ℕ) := fun i => {ω | y < (ω i : ℝ) - 1}
  have hset : {ω : Fin m → ℕ | ∃ i : Fin m, y < (ω i : ℝ) - 1} = ⋃ i, E i := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
  have hi (i : Fin m) : P.real (E i) ≤ stepTail μ y := by
    have hp := measurePreserving_eval (fun _ : Fin m => μ.toMeasure) i
    have heq : P (E i) = μ.toMeasure {k : ℕ | y < (k : ℝ) - 1} := by
      rw [← hp.map_eq, Measure.map_apply hp.measurable (Set.to_countable _).measurableSet]
      rfl
    change (P (E i)).toReal ≤ stepTail μ y
    rw [heq, stepTail]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro k hk
    change y ≤ (k : ℝ) - 1
    exact le_of_lt hk
  rw [hset]
  exact (measureReal_iUnion_fintype_le _).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))

/-- There is no increment of drift-scale size in the unconditioned sample. -/
theorem maximum_step_probability_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ∃ i : Fin (n - 1), δ * centering μ a n < (ω i : ℝ) - 1}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨L, hm, hp, hL, hmass⟩ := hμ.2
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hdt := hbt.const_mul_atTop hδ
  have hr := centering_witness_ratio_tendsto_zero μ hμ L hm hp hL hmass ha
  have hratio := (hL δ hδ).comp hbt
  have hlim : Tendsto (fun n : ℕ => (2 / δ) *
      ((n : ℝ) * L (centering μ a n) / centering μ a n) *
      (L (δ * centering μ a n) / L (centering μ a n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, mul_zero] using (hr.const_mul (2 / δ)).mul hratio
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hlim
  filter_upwards [hdt.eventually (stepTail_le_two_witness μ L hm hp hL hmass),
    hbt.eventually_gt_atTop 0, hbt.eventually hp] with n hn hbn hLn
  apply (maximum_step_probability_le μ (n - 1) (δ * centering μ a n)).trans
  have htail0 : 0 ≤ stepTail μ (δ * centering μ a n) := ENNReal.toReal_nonneg
  have hmle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n 1)
  have h1 := mul_le_mul_of_nonneg_right hmle htail0
  have h2 := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  apply (h1.trans h2).trans_eq
  field_simp

end CriticalTrees.Cauchy
