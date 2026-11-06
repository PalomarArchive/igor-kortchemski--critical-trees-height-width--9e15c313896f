module

public import CriticalTrees.Cauchy.ScaleSequences
public import CriticalTrees.Cauchy.TailMeanSlowVariation
public import CriticalTrees.Probability.SlowVariationMovingRatio
import Mathlib.Tactic

/-! # Centering and width scales for critical Cauchy offspring laws -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace CriticalTrees.Cauchy

private theorem offspringTail_eq_integral (μ : PMF ℕ) (x : ℝ) :
    offspringTail μ x = ∫ k : ℕ, (if x ≤ (k : ℝ) then (1 : ℝ) else 0) ∂μ.toMeasure := by
  unfold offspringTail
  symm
  simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Measure.real] using
    (integral_indicator_one (μ := μ.toMeasure)
      (s := {k : ℕ | x ≤ (k : ℝ)}) (Set.to_countable _).measurableSet)

private theorem integrable_threshold_const (μ : PMF ℕ) (x c : ℝ) :
    Integrable (fun k : ℕ => if x ≤ (k : ℝ) then c else 0) μ.toMeasure := by
  let : IsFiniteMeasure μ.toMeasure := inferInstance
  classical
  convert (integrable_const c).indicator
    (show MeasurableSet {k : ℕ | x ≤ (k : ℝ)} from (Set.to_countable _).measurableSet) using 1
  funext k
  simp [Set.indicator]
  all_goals infer_instance

/-- Under criticality, the centered integral on `X > a` is the difference
between the offspring first-moment tail and the offspring tail probability. -/
private theorem integral_step_gt (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (a : ℝ) (ha : 0 ≤ a) :
    (∫ k : ℕ, (if a < (k : ℝ) - 1 then (k : ℝ) - 1 else 0) ∂μ.toMeasure) =
      tailFirstMoment μ ((⌊a⌋₊ : ℝ) + 2) - offspringTail μ ((⌊a⌋₊ : ℝ) + 2) := by
  have hstep : Integrable (fun k : ℕ => (k : ℝ) - 1) μ.toMeasure :=
    (Law.integrable_natCast_of_critical μ hm).sub (integrable_const 1)
  have hiff (k : ℕ) : a < (k : ℝ) - 1 ↔ (⌊a⌋₊ : ℝ) + 2 ≤ (k : ℝ) := by
    constructor
    · intro h
      have hk1 : 1 ≤ k := by
        by_contra hk
        have : k = 0 := by omega
        subst k
        norm_num at h
        linarith
      have ha' : a < ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        linarith
      have hf : ⌊a⌋₊ < k - 1 := (Nat.floor_lt ha).2 ha'
      exact_mod_cast (show ⌊a⌋₊ + 2 ≤ k by omega)
    · intro h
      have hk : ⌊a⌋₊ + 2 ≤ k := by exact_mod_cast h
      have hk1 : 1 ≤ k := by omega
      have hf : ⌊a⌋₊ < k - 1 := by omega
      have ha' := (Nat.floor_lt ha).1 hf
      rw [Nat.cast_sub hk1, Nat.cast_one] at ha'
      linarith
  rw [tailFirstMoment, offspringTail_eq_integral, ← integral_sub
    (Law.integrable_threshold_natCast_of_critical μ hm _) (integrable_threshold_const μ _ 1)]
  apply integral_congr_ae
  filter_upwards with k
  by_cases hk : a < (k : ℝ) - 1
  · have hk' := (hiff k).1 hk
    simp [hk, hk']
  · have hk' : ¬(⌊a⌋₊ : ℝ) + 2 ≤ (k : ℝ) := fun h => hk ((hiff k).2 h)
    simp [hk, hk']

theorem centering_eq_tail (μ : PMF ℕ) (hm : Law.IsCritical μ) (a : ℕ → ℝ) (n : ℕ)
    (ha : 1 ≤ a n) :
    centering μ a n = (n : ℝ) * (tailFirstMoment μ ((⌊a n⌋₊ : ℝ) + 2) -
      offspringTail μ ((⌊a n⌋₊ : ℝ) + 2)) := by
  let x := a n
  let trunc : ℕ → ℝ := fun k => if |(k : ℝ) - 1| ≤ x then (k : ℝ) - 1 else 0
  let upper : ℕ → ℝ := fun k => if x < (k : ℝ) - 1 then (k : ℝ) - 1 else 0
  have hstep : Integrable (fun k : ℕ => (k : ℝ) - 1) μ.toMeasure :=
    (Law.integrable_natCast_of_critical μ hm).sub (integrable_const 1)
  have htrunc : Integrable trunc μ.toMeasure := by
    classical
    convert hstep.indicator
      (show MeasurableSet {k : ℕ | |(k : ℝ) - 1| ≤ x} from (Set.to_countable _).measurableSet) using 1
    funext k
    simp [trunc, Set.indicator]
  have hupper : Integrable upper μ.toMeasure := by
    classical
    convert hstep.indicator
      (show MeasurableSet {k : ℕ | x < (k : ℝ) - 1} from (Set.to_countable _).measurableSet) using 1
    funext k
    simp [upper, Set.indicator]
  have hdecomp : (fun k => trunc k + upper k) = (fun k : ℕ => (k : ℝ) - 1) := by
    funext k
    cases k with
    | zero =>
        have hx1 : 1 ≤ x := ha
        have hnx : ¬x < -1 := by linarith
        simp [trunc, upper, hx1, hnx]
    | succ k =>
        have hk : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
        simp only [trunc, upper, hk, abs_of_nonneg (show (0 : ℝ) ≤ k by positivity)]
        by_cases h : (k : ℝ) ≤ x <;> simp [h]
  have hmean : (∫ k : ℕ, ((k : ℝ) - 1) ∂μ.toMeasure) = 0 := by
    rw [integral_sub (Law.integrable_natCast_of_critical μ hm) (integrable_const 1),
      Law.integral_natCast_eq_one_of_critical μ hm]
    simp
  have hsum : (∫ k, trunc k ∂μ.toMeasure) + (∫ k, upper k ∂μ.toMeasure) = 0 := by
    rw [← integral_add htrunc hupper, hdecomp, hmean]
  have hu := integral_step_gt μ hm x (zero_le_one.trans ha)
  unfold centering
  change -((n : ℝ) * ∫ k, trunc k ∂μ.toMeasure) = _
  rw [show (∫ k, trunc k ∂μ.toMeasure) = -(∫ k, upper k ∂μ.toMeasure) by linarith, hu]
  dsimp [x]
  ring

theorem tailFirstMoment_ge_mul_offspringTail (μ : PMF ℕ) (hm : Law.IsCritical μ) (x : ℝ) :
    x * offspringTail μ x ≤ tailFirstMoment μ x := by
  rw [offspringTail_eq_integral, ← integral_const_mul]
  have hleft : Integrable (fun k : ℕ => x * (if x ≤ (k : ℝ) then (1 : ℝ) else 0)) μ.toMeasure := by
    convert integrable_threshold_const μ x x using 1
    funext k
    split_ifs <;> simp
  rw [tailFirstMoment]
  apply integral_mono hleft (Law.integrable_threshold_natCast_of_critical μ hm x)
  intro k
  by_cases hk : x ≤ (k : ℝ) <;> simp [hk]

private theorem offspringTail_add_one_eq_stepTail (μ : PMF ℕ) (x : ℝ) :
    offspringTail μ (x + 1) = stepTail μ x := by
  unfold offspringTail stepTail
  congr 2
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private theorem offspringTail_floor_add_two_le_stepTail (μ : PMF ℕ) (x : ℝ) :
    offspringTail μ ((⌊x⌋₊ : ℝ) + 2) ≤ stepTail μ x := by
  unfold offspringTail stepTail
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro k hk
  change (⌊x⌋₊ : ℝ) + 2 ≤ (k : ℝ) at hk
  change x ≤ (k : ℝ) - 1
  linarith [Nat.lt_floor_add_one x]

private theorem tailFirstMoment_floor_add_two_div_tendsto_one (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (hat : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ => tailFirstMoment μ ((⌊a n⌋₊ : ℝ) + 2) / tailFirstMoment μ (a n))
      atTop (𝓝 1) := by
  have hfloor : Tendsto (fun n : ℕ => (⌊a n⌋₊ : ℝ) / a n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hat
  have hinv : Tendsto (fun n : ℕ => (a n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hat
  have htwo : Tendsto (fun n : ℕ => 2 * (a n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
  have hr : Tendsto (fun n : ℕ => ((⌊a n⌋₊ : ℝ) + 2) / a n) atTop (𝓝 1) := by
    simpa only [add_div, div_eq_mul_inv, Nat.cast_ofNat, add_mul, add_zero] using hfloor.add htwo
  have hcomp := Probability.slowlyVarying_ratio_of_tendsto_factor
    (measurable_tailFirstMoment μ hμ.1) (Eventually.of_forall hμ.tailFirstMoment_pos)
    (tailFirstMoment_slowlyVarying μ hμ) hat hr zero_lt_one
  apply hcomp.congr'
  filter_upwards [hat.eventually (eventually_gt_atTop 0)] with n hn
  rw [div_mul_cancel₀ _ hn.ne']

theorem widthScale_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (hat : Tendsto a atTop atTop) :
    Tendsto (widthScale μ a) atTop atTop := by
  have hprod : Tendsto (fun n : ℕ => (a n + 1) * ((n : ℝ) * stepTail μ (a n))) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 hat).atTop_mul_pos zero_lt_one ha
  apply tendsto_atTop_mono' atTop ?_ hprod
  apply Eventually.of_forall
  intro n
  change (a n + 1) * ((n : ℝ) * stepTail μ (a n)) ≤ (n : ℝ) * tailFirstMoment μ (a n)
  calc
    (a n + 1) * ((n : ℝ) * stepTail μ (a n)) =
        (n : ℝ) * ((a n + 1) * offspringTail μ (a n + 1)) := by
      rw [offspringTail_add_one_eq_stepTail]
      ring
    _ ≤ (n : ℝ) * tailFirstMoment μ (a n) :=
      mul_le_mul_of_nonneg_left
        ((tailFirstMoment_ge_mul_offspringTail μ hμ.1 (a n + 1)).trans
          (antitone_tailFirstMoment μ hμ.1 (show a n ≤ a n + 1 by linarith)))
        (Nat.cast_nonneg n)

theorem centering_div_widthScale_tendsto_one (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (hat : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ => centering μ a n / widthScale μ a n) atTop (𝓝 1) := by
  have hT := tailFirstMoment_floor_add_two_div_tendsto_one μ hμ hat
  have hwidth := widthScale_tendsto_atTop μ hμ ha hat
  have hinv : Tendsto (fun n : ℕ => (widthScale μ a n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hwidth
  have hupper : Tendsto (fun n : ℕ => ((n : ℝ) * stepTail μ (a n)) / widthScale μ a n)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul] using ha.mul hinv
  have hp : Tendsto (fun n : ℕ =>
      offspringTail μ ((⌊a n⌋₊ : ℝ) + 2) / tailFirstMoment μ (a n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg ENNReal.toReal_nonneg (hμ.tailFirstMoment_pos (a n)).le) ?_ hupper
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      offspringTail μ ((⌊a n⌋₊ : ℝ) + 2) / tailFirstMoment μ (a n) ≤
          stepTail μ (a n) / tailFirstMoment μ (a n) := by
        exact (div_le_div_iff_of_pos_right (hμ.tailFirstMoment_pos (a n))).2
          (offspringTail_floor_add_two_le_stepTail μ (a n))
      _ = ((n : ℝ) * stepTail μ (a n)) / widthScale μ a n := by
        unfold widthScale
        field_simp [hnpos.ne']
  have hlim : Tendsto (fun n : ℕ =>
      tailFirstMoment μ ((⌊a n⌋₊ : ℝ) + 2) / tailFirstMoment μ (a n) -
        offspringTail μ ((⌊a n⌋₊ : ℝ) + 2) / tailFirstMoment μ (a n)) atTop (𝓝 1) := by
    simpa only [sub_zero] using hT.sub hp
  apply hlim.congr'
  filter_upwards [hat.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with n han hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [centering_eq_tail μ hμ.1 a n han]
  unfold widthScale
  field_simp [hnpos.ne', (hμ.tailFirstMoment_pos (a n)).ne']

theorem centering_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (hat : Tendsto a atTop atTop) :
    Tendsto (centering μ a) atTop atTop := by
  have hratio := centering_div_widthScale_tendsto_one μ hμ ha hat
  have hwidth := widthScale_tendsto_atTop μ hμ ha hat
  have hprod := hratio.pos_mul_atTop zero_lt_one hwidth
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_mul_cancel₀ _ (mul_ne_zero hnpos.ne' (hμ.tailFirstMoment_pos (a n)).ne')

end CriticalTrees.Cauchy
