module

public import CriticalTrees.Cauchy.DeletionDensity
public import CriticalTrees.Cauchy.MaximalWeakLaw
import Mathlib.Tactic

/-! # Probability estimates for the deletion-density argument -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace CriticalTrees.Cauchy

private theorem highStep_measureReal_le (μ : PMF ℕ) (b : ℝ) (m : ℕ) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure).real
      {ω | ∃ i : Fin m, b < (ω i : ℝ) - 1}) ≤ (m : ℝ) * stepTail μ b := by
  let P := Measure.pi fun _ : Fin m => μ.toMeasure
  let E : Fin m → Set (Fin m → ℕ) := fun i => {ω | b < (ω i : ℝ) - 1}
  have hset : {ω : Fin m → ℕ | ∃ i : Fin m, b < (ω i : ℝ) - 1} = ⋃ i, E i := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
  have hi (i : Fin m) : P.real (E i) ≤ stepTail μ b := by
    have hpres := measurePreserving_eval (fun _ : Fin m => μ.toMeasure) i
    have heq : P (E i) = μ.toMeasure {k : ℕ | b < (k : ℝ) - 1} := by
      rw [← hpres.map_eq, Measure.map_apply hpres.measurable (Set.to_countable _).measurableSet]
      rfl
    change (P (E i)).toReal ≤ stepTail μ b
    rw [heq, stepTail]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro k hk
    exact (show b < (k : ℝ) - 1 from hk).le
  rw [hset]
  calc
    P.real (⋃ i, E i) ≤ ∑ i : Fin m, P.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, stepTail μ b := Finset.sum_le_sum fun i _ => hi i
    _ = (m : ℝ) * stepTail μ b := by simp

/-- The probability of a step larger than a fixed multiple of the centering scale vanishes. -/
theorem highStep_measureReal_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure).real
      {ω | ∃ i : Fin (n - 1), η * centering μ a n < (ω i : ℝ) - 1})) atTop (𝓝 0) := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  let b : ℕ → ℝ := centering μ a
  have hb : Tendsto b atTop atTop := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hηb : Tendsto (fun n => η * b n) atTop atTop := hb.const_mul_atTop hη
  have hr := centering_witness_ratio_tendsto_zero μ hμ L hmeas hpos hL hmass ha
  have hLratio : Tendsto (fun n => L (η * b n) / L (b n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_comm] using (hL η hη).comp hb
  have hboundlim : Tendsto (fun n : ℕ => (2 / η) *
      ((n : ℝ) * L (b n) / b n) * (L (η * b n) / L (b n))) atTop (𝓝 0) := by
    simpa only [b, mul_assoc, zero_mul, mul_zero] using
      (tendsto_const_nhds (x := (2 / η))).mul (hr.mul hLratio)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hboundlim
  filter_upwards [hb.eventually_ge_atTop 1, hb.eventually hpos,
    hηb.eventually (stepTail_le_two_witness μ L hmeas hpos hL hmass),
    hηb.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb1 hLb htail hηbpos hn
  calc
    _ ≤ ((n - 1 : ℕ) : ℝ) * stepTail μ (η * b n) := highStep_measureReal_le _ _ _
    _ ≤ (n : ℝ) * (2 * L (η * b n) / (η * b n)) := by
      apply mul_le_mul (by exact_mod_cast Nat.sub_le n 1) htail ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    _ = (2 / η) * ((n : ℝ) * L (b n) / b n) * (L (η * b n) / L (b n)) := by
      have hbpos : 0 < b n := zero_lt_one.trans_le hb1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp [hη.ne', hηbpos.ne', hbpos.ne', hLb.ne']

private theorem walkSum_full_eq_stepWord_sum {m : ℕ} (y : Fin m → ℕ) :
    walkSum y m = (stepWord y).sum := by
  simp [walkSum, stepWord, List.sum_ofFn]

/-- Concentration of the terminal centered walk sum at `-b n`, in probability. -/
theorem terminalWalk_bad_measureReal_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure).real
      {ω | η * centering μ a n < |(walkSum ω (n - 1) : ℝ) + centering μ a n|}))
      atTop (𝓝 0) := by
  have hb : Tendsto (centering μ a) atTop atTop :=
    centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := min (η / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hbound := maximal_weak_law μ hμ ha hδ
  have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hraw : Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    apply hraw.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp [hnpos.ne']
  let ρ : ℝ := min (η / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hclose := Metric.tendsto_nhds.mp hratio ρ hρ
  filter_upwards [hbound, hb.eventually_gt_atTop 0, hclose,
    eventually_gt_atTop (0 : ℕ)] with n hn hbpos hclose hnposNat
  have hsubset : {ω : Fin (n - 1) → ℕ |
      η * centering μ a n < |(walkSum ω (n - 1) : ℝ) + centering μ a n|} ⊆
      {ω : Fin (n - 1) → ℕ | ∃ j : ℕ, j ≤ n - 1 ∧ δ * centering μ a n <
        |(walkSum ω j : ℝ) + (j : ℝ) / n * centering μ a n|} := by
    intro y hy
    change η * centering μ a n < |(walkSum y (n - 1) : ℝ) + centering μ a n| at hy
    refine ⟨n - 1, le_rfl, ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
    have hc : |((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1| < ρ := by
      simpa only [Real.dist_eq] using hclose
    have hle : |(1 : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ)| ≤ η / 2 := by
      rw [abs_sub_comm]
      exact hc.le.trans (min_le_left _ _)
    have herr : |(1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ)) * centering μ a n| ≤
        (η / 2) * centering μ a n := by
      calc
        |(1 - ((n - 1 : ℕ) : ℝ) / n) * centering μ a n| =
            |1 - ((n - 1 : ℕ) : ℝ) / n| * |centering μ a n| := abs_mul _ _
        _ ≤ (η / 2) * centering μ a n := by
          rw [abs_of_pos hbpos]
          exact mul_le_mul_of_nonneg_right hle hbpos.le
    have hδη : δ ≤ η / 2 := min_le_left _ _
    have htri : |(walkSum y (n - 1) : ℝ) + ((n - 1 : ℕ) : ℝ) / n * centering μ a n| ≥
        |(walkSum y (n - 1) : ℝ) + centering μ a n| -
          |(1 - ((n - 1 : ℕ) : ℝ) / n) * centering μ a n| := by
      have heq : (walkSum y (n - 1) : ℝ) + ((n - 1 : ℕ) : ℝ) / n * centering μ a n =
          ((walkSum y (n - 1) : ℝ) + centering μ a n) -
            (1 - ((n - 1 : ℕ) : ℝ) / n) * centering μ a n := by ring
      rw [heq]
      exact abs_sub_abs_le_abs_sub _ _
    have hbad : η * centering μ a n - (η / 2) * centering μ a n <
        |(walkSum y (n - 1) : ℝ) + ((n - 1 : ℕ) : ℝ) / n * centering μ a n| := by
      linarith
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδη hbpos.le)
    convert hbad using 1
    all_goals ring
  have hboundn := hn (n - 1) (Nat.sub_le n 1)
  have hleε := (measureReal_mono hsubset).trans hboundn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hδle : δ ≤ ε / 2 := min_le_right _ _
  linarith

end CriticalTrees.Cauchy
