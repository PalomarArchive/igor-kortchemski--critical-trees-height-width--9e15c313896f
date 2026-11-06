module

public import CriticalTrees.Cauchy.ScalarLimitDefinitions
public import CriticalTrees.Cauchy.LocalBridgeTruncation
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Tactic

/-! # Tightness on the scalar increment-quantile scale

For each fixed `K ≥ 1`, truncate at `K a n` and test at `4 K a n`.
The centering discrepancy is bounded by `n K a n P(X ≥ a n)`.
Only fixed-factor slow variation is needed for this tightness argument.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

private theorem abs_truncatedStep_le {y : ℝ} (hy : 1 ≤ y) (k : ℕ) :
    |truncatedStep y k| ≤ y := by
  rw [abs_le]
  have hh := truncatedStep_mem_Icc (zero_le_one.trans hy) k
  constructor <;> linarith [hh.1, hh.2]

private theorem trunc_mean_change (μ : PMF ℕ) {u v : ℝ}
    (hu : 1 ≤ u) (huv : u ≤ v) :
    |(∫ k, truncatedStep v k ∂μ.toMeasure) -
      (∫ k, truncatedStep u k ∂μ.toMeasure)| ≤ v * stepTail μ u := by
  have hv : 0 ≤ v := (zero_le_one.trans hu).trans huv
  have heq (k : ℕ) : truncatedStep v k - truncatedStep u k =
      if u < (k : ℝ) - 1 ∧ (k : ℝ) - 1 ≤ v then (k : ℝ) - 1 else 0 := by
    unfold truncatedStep
    split_ifs <;> simp_all <;> linarith
  have hlo (k : ℕ) : 0 ≤ truncatedStep v k - truncatedStep u k := by
    rw [heq]
    split_ifs with h
    · linarith [h.1]
    · rfl
  have hhi (k : ℕ) : truncatedStep v k - truncatedStep u k ≤
      v * (if u ≤ (k : ℝ) - 1 then (1 : ℝ) else 0) := by
    rw [heq]
    split_ifs <;> simp_all
    all_goals nlinarith
  have hconst : Integrable (fun k : ℕ => v *
      (if u ≤ (k : ℝ) - 1 then (1 : ℝ) else 0)) μ.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable v
    filter_upwards [] with k
    split_ifs <;> simp [abs_of_nonneg hv, hv]
  rw [← integral_sub (integrable_truncatedStep μ hv)
    (integrable_truncatedStep μ (zero_le_one.trans hu)),
    abs_of_nonneg (integral_nonneg hlo)]
  calc
    _ ≤ ∫ k : ℕ, v * (if u ≤ (k : ℝ) - 1 then (1 : ℝ) else 0) ∂μ.toMeasure :=
      integral_mono ((integrable_truncatedStep μ hv).sub
        (integrable_truncatedStep μ (zero_le_one.trans hu))) hconst hhi
    _ = v * stepTail μ u := by
      rw [integral_const_mul, stepTail]
      congr 1
      simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Measure.real] using
        (integral_indicator_one (μ := μ.toMeasure)
          (s := {k : ℕ | u ≤ (k : ℝ) - 1}) (Set.to_countable _).measurableSet)

private theorem centering_eq_truncatedStep (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ)
    (han : 1 ≤ a n) :
    centering μ a n = -(n : ℝ) * ∫ k, truncatedStep (a n) k ∂μ.toMeasure := by
  unfold centering
  rw [neg_mul]
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with k
  have hk : -1 ≤ (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh : |(k : ℝ) - 1| ≤ a n ↔ (k : ℝ) - 1 ≤ a n := by
    rw [abs_le]
    constructor
    · exact And.right
    · intro h
      exact ⟨by linarith, h⟩
  simp only [truncatedStep, hh]

private theorem integral_centered_truncated_sq_le (μ : PMF ℕ) {y : ℝ} (hy : 1 ≤ y) :
    (∫ k, (truncatedStep y k - ∫ j, truncatedStep y j ∂μ.toMeasure) ^ 2 ∂μ.toMeasure) ≤
      ∫ k, truncatedStep y k ^ 2 ∂μ.toMeasure := by
  let F := truncatedStep y
  let m := ∫ k, F k ∂μ.toMeasure
  have hi := integrable_truncatedStep μ (zero_le_one.trans hy)
  have hi2 := integrable_truncatedStep_sq μ (zero_le_one.trans hy)
  change (∫ k, (F k - m) ^ 2 ∂μ.toMeasure) ≤ ∫ k, F k ^ 2 ∂μ.toMeasure
  have heq : (fun k => (F k - m) ^ 2) =
      (fun k => F k ^ 2 - 2 * m * F k + m ^ 2) := by funext k; ring
  have hmid : Integrable (fun k => F k ^ 2 - 2 * m * F k) μ.toMeasure :=
    hi2.sub (hi.const_mul (2 * m))
  rw [heq, integral_add hmid (integrable_const (m ^ 2)),
    integral_sub (show Integrable (fun k => F k ^ 2) μ.toMeasure from hi2)
      (show Integrable (fun k => 2 * m * F k) μ.toMeasure from hi.const_mul (2 * m)),
    integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  change (∫ k, F k ^ 2 ∂μ.toMeasure) - 2 * m * m + m ^ 2 ≤ _
  nlinarith [sq_nonneg m]

private theorem highCutoff_bound (μ : PMF ℕ) (y : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ.toMeasure).real
      {ω | ∃ i : Fin n, y < (ω i : ℝ) - 1} ≤ (n : ℝ) * stepTail μ y := by
  let P := Measure.pi fun _ : Fin n => μ.toMeasure
  let E : Fin n → Set (Fin n → ℕ) := fun i => {ω | y < (ω i : ℝ) - 1}
  have hset : {ω : Fin n → ℕ | ∃ i : Fin n, y < (ω i : ℝ) - 1} = ⋃ i, E i := by
    ext ω
    simp only [E, mem_iUnion, mem_ofPred_eq]
  have hi (i : Fin n) : P.real (E i) ≤ stepTail μ y := by
    have hp := measurePreserving_eval (fun _ : Fin n => μ.toMeasure) i
    have heq : P (E i) = μ.toMeasure {k : ℕ | y < (k : ℝ) - 1} := by
      rw [← hp.map_eq, Measure.map_apply hp.measurable (Set.to_countable _).measurableSet]
      rfl
    change (P (E i)).toReal ≤ _
    rw [heq, stepTail]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro k hk
    exact (show y < (k : ℝ) - 1 from hk).le
  rw [hset]
  calc
    P.real (⋃ i, E i) ≤ ∑ i, P.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, stepTail μ y := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp

/-- A finite scalar tail estimate, retaining the centering discrepancy. -/
theorem scalar_truncation_tail_bound (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ)
    {y t : ℝ} (han : 1 ≤ a n) (hay : a n ≤ y) (ht : 0 < t) :
    (centeredScalarLaw μ a (centering μ a) n).real
      {z | (t + (n : ℝ) * y * stepTail μ (a n)) / a n < |z|} ≤
        (n : ℝ) * stepTail μ y + (n : ℝ) *
          (∫ k, truncatedStep y k ^ 2 ∂μ.toMeasure) / t ^ 2 := by
  let P := Measure.pi fun _ : Fin n => μ.toMeasure
  let m := ∫ k, truncatedStep y k ∂μ.toMeasure
  let g : ℕ → ℝ := fun k => truncatedStep y k - m
  have hy : 1 ≤ y := han.trans hay
  have hm : |m| ≤ y := by
    calc
      |m| ≤ ∫ k, |truncatedStep y k| ∂μ.toMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ _k : ℕ, y ∂μ.toMeasure := integral_mono
        (integrable_truncatedStep μ (zero_le_one.trans hy)).abs (integrable_const _)
          (abs_truncatedStep_le hy)
      _ = y := by simp
  have hg : ∀ k, |g k| ≤ 2 * y := by
    intro k
    calc
      |g k| ≤ |truncatedStep y k| + |-m| := abs_add_le _ _
      _ ≤ 2 * y := by rw [abs_neg]; linarith [abs_truncatedStep_le hy k]
  have hg0 : (∫ k, g k ∂μ.toMeasure) = 0 := by
    rw [show g = fun k => truncatedStep y k - m from rfl,
      integral_sub (integrable_truncatedStep μ (zero_le_one.trans hy)) (integrable_const _)]
    simp [m]
  have hshift : |(n : ℝ) * m + centering μ a n| ≤
      (n : ℝ) * y * stepTail μ (a n) := by
    rw [centering_eq_truncatedStep μ a n han]
    rw [show (n : ℝ) * m + -(n : ℝ) * (∫ k, truncatedStep (a n) k ∂μ.toMeasure) =
      (n : ℝ) * (m - ∫ k, truncatedStep (a n) k ∂μ.toMeasure) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    simpa only [mul_assoc, m] using
      mul_le_mul_of_nonneg_left (trunc_mean_change μ han hay) (Nat.cast_nonneg (α := ℝ) n)
  have hsub : {ω : Fin n → ℕ | t + (n : ℝ) * y * stepTail μ (a n) <
      |(∑ i : Fin n, ((ω i : ℝ) - 1)) + centering μ a n|} ⊆
      {ω | ∃ i : Fin n, y < (ω i : ℝ) - 1} ∪
        Probability.maxPrefixEvent g (m := n) t := by
    intro ω hω
    change t + (n : ℝ) * y * stepTail μ (a n) <
      |(∑ i : Fin n, ((ω i : ℝ) - 1)) + centering μ a n| at hω
    by_cases hh : ∃ i : Fin n, y < (ω i : ℝ) - 1
    · exact Or.inl hh
    · right
      have heq : Probability.coordPrefixSum g ω n =
          (∑ i : Fin n, ((ω i : ℝ) - 1)) - (n : ℝ) * m := by
        unfold Probability.coordPrefixSum
        simp only [g, Fin.is_lt, ite_true, truncatedStep,
          show ∀ i : Fin n, (ω i : ℝ) - 1 ≤ y from fun i => le_of_not_gt (fun h => hh ⟨i, h⟩)]
        rw [Finset.sum_sub_distrib]
        simp
      refine ⟨n, le_rfl, ?_⟩
      rw [heq]
      have htri : |(∑ i : Fin n, ((ω i : ℝ) - 1)) + centering μ a n| ≤
          |(∑ i : Fin n, ((ω i : ℝ) - 1)) - (n : ℝ) * m| +
            |(n : ℝ) * m + centering μ a n| := by
        convert abs_add_le ((∑ i : Fin n, ((ω i : ℝ) - 1)) - (n : ℝ) * m)
          ((n : ℝ) * m + centering μ a n) using 1
        congr 1
        ring
      linarith
  have hK := Probability.kolmogorov_maximal_iid μ g hg0 hg ht (m := n)
  have hmoment := integral_centered_truncated_sq_le μ hy
  have hprob : (centeredScalarLaw μ a (centering μ a) n).real
      {z | (t + (n : ℝ) * y * stepTail μ (a n)) / a n < |z|} =
        P.real {ω : Fin n → ℕ | t + (n : ℝ) * y * stepTail μ (a n) <
          |(∑ i : Fin n, ((ω i : ℝ) - 1)) + centering μ a n|} := by
    unfold centeredScalarLaw
    change (((StableTrees.walkLaw μ n).map
      (fun z : ℤ => ((z : ℝ) + centering μ a n) / a n)) _).toReal = (P _).toReal
    rw [Measure.map_apply (measurable_of_countable _)
      (by measurability), StableTrees.Scalar.walkLaw_eq_map_offspring_sum,
      Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    apply congrArg ENNReal.toReal
    apply congrArg P
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, Int.cast_sum, Int.cast_sub, Int.cast_natCast,
      Int.cast_one, abs_div, abs_of_pos (zero_lt_one.trans_le han)]
    exact div_lt_div_iff_of_pos_right (zero_lt_one.trans_le han)
  rw [hprob]
  calc
    _ ≤ P.real ({ω | ∃ i : Fin n, y < (ω i : ℝ) - 1} ∪
        Probability.maxPrefixEvent g (m := n) t) := measureReal_mono hsub
    _ ≤ P.real {ω | ∃ i : Fin n, y < (ω i : ℝ) - 1} +
        P.real (Probability.maxPrefixEvent g (m := n) t) := measureReal_union_le _ _
    _ ≤ (n : ℝ) * stepTail μ y + (n : ℝ) *
        (∫ k, g k ^ 2 ∂μ.toMeasure) / t ^ 2 := add_le_add (highCutoff_bound μ y n) hK
    _ ≤ _ := by gcongr

/-- An eventual tail estimate for each fixed cutoff multiplier. The eventual
threshold may depend on `K`; this is sufficient for tightness. -/
theorem scalar_tail_eventually_le (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      (centeredScalarLaw μ a (centering μ a) n).real {z | 4 * K < |z|} ≤ 6 / K := by
  obtain ⟨L, hm, hp, hL, hmass⟩ := hμ.2
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hat := ha.tendsto_atTop hμ
  have hKt := hat.const_mul_atTop hKpos
  have hscale := ha.mul_witness_div_tendsto_one hμ L hm hp hL hmass
  have hratio := (hL K hKpos).comp hat
  have hs : Tendsto (fun n : ℕ => (n : ℝ) * L (K * a n) / a n) atTop (𝓝 1) := by
    have hh := hscale.mul hratio
    simp only [one_mul] at hh
    apply hh.congr'
    filter_upwards [hat.eventually hp] with n hn
    simp only [Function.comp_def]
    field_simp [hn.ne']
  filter_upwards [hat.eventually_ge_atTop 1,
    ha.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hs.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hKt.eventually (stepTail_le_two_witness μ L hm hp hL hmass),
    hKt.eventually (truncatedSecondMoment_le μ L hm hp hL hmass),
    hKt.eventually hp] with n han htaila hsN htail hsecond hLN
  have hanpos : 0 < a n := zero_lt_one.trans_le han
  have hay : a n ≤ K * a n := by nlinarith
  have hypos : 0 < K * a n := mul_pos hKpos hanpos
  have ht : 0 < 2 * K * a n := by positivity
  have hshift : (n : ℝ) * (K * a n) * stepTail μ (a n) ≤ 2 * K * a n := by
    have hh := mul_le_mul_of_nonneg_right htaila.le hypos.le
    nlinarith
  have hthresh : (2 * K * a n + (n : ℝ) * (K * a n) * stepTail μ (a n)) / a n ≤
      4 * K := by
    apply (div_le_iff₀ hanpos).2
    nlinarith
  have hprob := scalar_truncation_tail_bound μ a n han hay ht
  have hlarge : (n : ℝ) * stepTail μ (K * a n) ≤ 4 / K := by
    apply (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)).trans
    apply (le_div_iff₀ hKpos).2
    have hh : (n : ℝ) * L (K * a n) ≤ 2 * a n :=
      (div_lt_iff₀ hanpos).mp hsN |>.le
    field_simp [hanpos.ne']
    nlinarith
  have hmoment : (∫ k, truncatedStep (K * a n) k ^ 2 ∂μ.toMeasure) ≤
      4 * (K * a n) * L (K * a n) := by
    have heq : (fun k : ℕ => truncatedStep (K * a n) k ^ 2) =
        (fun k : ℕ => if (k : ℝ) - 1 ≤ K * a n then ((k : ℝ) - 1) ^ 2 else 0) := by
      funext k
      simp [truncatedStep]
    rw [heq]
    exact hsecond
  have hvar : (n : ℝ) * (∫ k, truncatedStep (K * a n) k ^ 2 ∂μ.toMeasure) /
      (2 * K * a n) ^ 2 ≤ 2 / K := by
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmoment (Nat.cast_nonneg n)) (sq_nonneg _)).trans
    calc
      (n : ℝ) * (4 * (K * a n) * L (K * a n)) / (2 * K * a n) ^ 2 =
          ((n : ℝ) * L (K * a n) / a n) / K := by field_simp; ring
      _ ≤ 2 / K := div_le_div_of_nonneg_right hsN.le hKpos.le
  calc
    _ ≤ (centeredScalarLaw μ a (centering μ a) n).real
        {z | (2 * K * a n + (n : ℝ) * (K * a n) * stepTail μ (a n)) / a n < |z|} :=
      measureReal_mono fun _ hz => hthresh.trans_lt hz
    _ ≤ (n : ℝ) * stepTail μ (K * a n) + (n : ℝ) *
        (∫ k, truncatedStep (K * a n) k ^ 2 ∂μ.toMeasure) / (2 * K * a n) ^ 2 := hprob
    _ ≤ 4 / K + 2 / K := add_le_add hlarge hvar
    _ = 6 / K := by ring

/-- The printed centered scalar laws form a tight family. -/
theorem scalar_laws_tight (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    IsTightMeasureSet (Set.range (centeredScalarLaw μ a (centering μ a))) := by
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  have hbound : Tendsto (fun r : ℝ => ENNReal.ofReal (24 / r)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (show Tendsto (fun r : ℝ => 24 / r) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_id)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with r hr
  have hK : 1 ≤ r / 4 := by linarith
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [scalar_tail_eventually_le μ hμ ha hK] with n hn
  have hh : (centeredScalarLaw μ a (centering μ a) n).real {z | r < ‖z‖} ≤ 24 / r := by
    simpa only [Real.norm_eq_abs, show 4 * (r / 4) = r by ring,
      show 6 / (r / 4) = 24 / r by ring] using hn
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hh

end CriticalTrees.Cauchy
