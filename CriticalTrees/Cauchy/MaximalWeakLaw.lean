module

public import CriticalTrees.Cauchy.TruncatedMoments
public import CriticalTrees.Cauchy.TailMeanComparison
public import CriticalTrees.Cauchy.Centering
public import CriticalTrees.Probability.KolmogorovMaximal
import Mathlib.Tactic

/-! # Truncated moments and the maximal weak law for Cauchy walks -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- Partial sum `S_j = Σ_{i<j} (ω i - 1)` (zero for `j = 0`; capped at `m`). -/
def walkSum {m : ℕ} (ω : Fin m → ℕ) (j : ℕ) : ℤ :=
  ∑ i : Fin m, if (i : ℕ) < j then ((ω i : ℤ) - 1) else 0

private theorem stepQuantile_div_centering_tendsto_zero (μ : PMF ℕ)
    (hμ : IsLocalCauchy μ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => a n / centering μ a n) atTop (𝓝 0) := by
  have hat := ha.tendsto_atTop hμ
  have hscale := ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass
  have hsmall := (witness_div_tailFirstMoment_tendsto_zero μ hμ.1 L hmeas hpos hL hmass).comp hat
  have hcenter := centering_div_widthScale_tendsto_one μ hμ ha hat
  have hbt := centering_tendsto_atTop μ hμ ha hat
  have hlim := (hscale.inv₀ one_ne_zero).mul (hsmall.mul (hcenter.inv₀ one_ne_zero))
  simp only [inv_one, zero_mul, mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [hat.eventually hpos, hat.eventually (eventually_gt_atTop (0 : ℝ)),
    hbt.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with n hLa ha_pos hb_pos hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := hμ.tailFirstMoment_pos (a n)
  simp only [Function.comp_def, widthScale]
  field_simp [ha_pos.ne', hLa.ne', hnpos.ne', hb.ne', hb_pos.ne']

private theorem centering_tail_mean_ratio (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => tailFirstMoment μ (centering μ a n) / tailFirstMoment μ (a n))
      atTop (𝓝 1) := by
  have hat := ha.tendsto_atTop hμ
  have hbt := centering_tendsto_atTop μ hμ ha hat
  have hab := stepQuantile_div_centering_tendsto_zero μ hμ L hmeas hpos hL hmass ha
  have hac : ∀ᶠ n : ℕ in atTop, a n ≤ centering μ a n := by
    have hlt := hab.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hlt, hbt.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hb
    exact ((div_lt_one hb).mp hn).le
  have hscale := ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass
  have hcenter := centering_div_widthScale_tendsto_one μ hμ ha hat
  have hcK : ∀ᶠ n : ℕ in atTop,
      centering μ a n ≤ 4 * (a n * tailFirstMoment μ (a n) / L (a n)) := by
    have hcenter2 := hcenter.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    have hscale2 := hscale.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [hcenter2, hscale2, hat.eventually hpos,
      hat.eventually (eventually_gt_atTop (0 : ℝ)), eventually_gt_atTop (0 : ℕ)]
      with n hc hs hLa ha_pos hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hTa := hμ.tailFirstMoment_pos (a n)
    have hwidth : 0 < (n : ℝ) * tailFirstMoment μ (a n) := mul_pos hnpos hTa
    dsimp only [widthScale] at hc
    rw [div_lt_iff₀ hwidth] at hc
    rw [div_lt_iff₀ ha_pos] at hs
    have hs' : (n : ℝ) * tailFirstMoment μ (a n) <
        2 * (a n * tailFirstMoment μ (a n) / L (a n)) := by
      rw [show 2 * (a n * tailFirstMoment μ (a n) / L (a n)) =
        (2 * a n * tailFirstMoment μ (a n)) / L (a n) by ring]
      apply (lt_div_iff₀ hLa).2
      nlinarith [mul_lt_mul_of_pos_right hs hTa]
    linarith
  exact tailFirstMoment_ratio_far μ hμ L hmeas hpos hL hmass hat hac hcK

private theorem integrable_step_threshold_const (μ : PMF ℕ) (x c : ℝ) :
    Integrable (fun k : ℕ => if x ≤ (k : ℝ) then c else 0) μ.toMeasure := by
  let : IsFiniteMeasure μ.toMeasure := inferInstance
  classical
  convert (integrable_const c).indicator
    (show MeasurableSet {k : ℕ | x ≤ (k : ℝ)} from (Set.to_countable _).measurableSet) using 1
  funext k
  simp [Set.indicator]
  all_goals infer_instance

private theorem offspringTail_eq_indicator_integral (μ : PMF ℕ) (x : ℝ) :
    offspringTail μ x = ∫ k : ℕ, (if x ≤ (k : ℝ) then (1 : ℝ) else 0) ∂μ.toMeasure := by
  unfold offspringTail
  symm
  simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Measure.real] using
    (integral_indicator_one (μ := μ.toMeasure)
      (s := {k : ℕ | x ≤ (k : ℝ)}) (Set.to_countable _).measurableSet)

private theorem integral_step_gt_eq_tailFirstMoment_sub (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ k : ℕ, (if x < (k : ℝ) - 1 then (k : ℝ) - 1 else 0) ∂μ.toMeasure) =
      tailFirstMoment μ ((⌊x⌋₊ : ℝ) + 2) - offspringTail μ ((⌊x⌋₊ : ℝ) + 2) := by
  have hstep : Integrable (fun k : ℕ => (k : ℝ) - 1) μ.toMeasure :=
    (Law.integrable_natCast_of_critical μ hm).sub (integrable_const 1)
  have hiff (k : ℕ) : x < (k : ℝ) - 1 ↔ (⌊x⌋₊ : ℝ) + 2 ≤ (k : ℝ) := by
    constructor
    · intro h
      have hk1 : 1 ≤ k := by
        by_contra hk
        have : k = 0 := by omega
        subst k
        norm_num at h
        linarith
      have hx' : x < ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        linarith
      have hf : ⌊x⌋₊ < k - 1 := (Nat.floor_lt hx).2 hx'
      exact_mod_cast (show ⌊x⌋₊ + 2 ≤ k by omega)
    · intro h
      have hk : ⌊x⌋₊ + 2 ≤ k := by exact_mod_cast h
      have hk1 : 1 ≤ k := by omega
      have hf : ⌊x⌋₊ < k - 1 := by omega
      have hx' := (Nat.floor_lt hx).1 hf
      rw [Nat.cast_sub hk1, Nat.cast_one] at hx'
      linarith
  rw [tailFirstMoment, offspringTail_eq_indicator_integral, ← integral_sub
    (Law.integrable_threshold_natCast_of_critical μ hm _) (integrable_step_threshold_const μ _ 1)]
  apply integral_congr_ae
  filter_upwards with k
  by_cases hk : x < (k : ℝ) - 1
  · have hk' := (hiff k).1 hk
    simp [hk, hk']
  · have hk' : ¬(⌊x⌋₊ : ℝ) + 2 ≤ (k : ℝ) := fun h => hk ((hiff k).2 h)
    simp [hk, hk']

private theorem tailFirstMoment_floor_add_two_ratio (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {c : ℕ → ℝ} (hct : Tendsto c atTop atTop) :
    Tendsto (fun n : ℕ =>
      tailFirstMoment μ ((⌊c n⌋₊ : ℝ) + 2) / tailFirstMoment μ (c n)) atTop (𝓝 1) := by
  have hfloor : Tendsto (fun n : ℕ => (⌊c n⌋₊ : ℝ) / c n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hct
  have hinv : Tendsto (fun n : ℕ => (c n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hct
  have htwo : Tendsto (fun n : ℕ => 2 * (c n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
  have hr : Tendsto (fun n : ℕ => ((⌊c n⌋₊ : ℝ) + 2) / c n) atTop (𝓝 1) := by
    simpa only [add_div, div_eq_mul_inv, Nat.cast_ofNat, add_mul, add_zero] using hfloor.add htwo
  have hcomp := Probability.slowlyVarying_ratio_of_tendsto_factor
    (measurable_tailFirstMoment μ hμ.1) (Eventually.of_forall hμ.tailFirstMoment_pos)
    (tailFirstMoment_slowlyVarying μ hμ) hct hr zero_lt_one
  apply hcomp.congr'
  filter_upwards [hct.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  rw [div_mul_cancel₀ _ hn.ne']

private theorem offspringTail_div_tailFirstMoment_tendsto_zero (μ : PMF ℕ)
    (hμ : IsLocalCauchy μ) {c : ℕ → ℝ} (hct : Tendsto c atTop atTop) :
    Tendsto (fun n : ℕ => offspringTail μ (c n) / tailFirstMoment μ (c n)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp hct)
  · exact Eventually.of_forall fun n => div_nonneg ENNReal.toReal_nonneg (tailFirstMoment_nonneg μ _)
  · filter_upwards [hct.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    have hT := hμ.tailFirstMoment_pos (c n)
    have hbound := tailFirstMoment_ge_mul_offspringTail μ hμ.1 (c n)
    apply (div_le_iff₀ hT).2
    calc
      offspringTail μ (c n) = (offspringTail μ (c n) * c n) / c n := by field_simp
      _ ≤ tailFirstMoment μ (c n) / c n :=
        div_le_div_of_nonneg_right (by simpa only [mul_comm] using hbound) hn.le
      _ = (c n)⁻¹ * tailFirstMoment μ (c n) := by ring

private theorem scaled_centering_tail_mean_ratio (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      tailFirstMoment μ (c * centering μ a n) / tailFirstMoment μ (a n)) atTop (𝓝 1) := by
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hcb : Tendsto (fun n : ℕ => c * centering μ a n) atTop atTop := hbt.const_mul_atTop hc
  have hfactor : Tendsto (fun n : ℕ => c * centering μ a n / centering μ a n) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hbt.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    simpa only [mul_comm] using (mul_div_cancel_left₀ c hn.ne').symm
  have hratio0 := Probability.slowlyVarying_ratio_of_tendsto_factor
    (measurable_tailFirstMoment μ hμ.1) (Eventually.of_forall hμ.tailFirstMoment_pos)
    (tailFirstMoment_slowlyVarying μ hμ) hbt hfactor hc
  have hratio : Tendsto (fun n : ℕ =>
      tailFirstMoment μ (c * centering μ a n) / tailFirstMoment μ (centering μ a n)) atTop (𝓝 1) := by
    apply hratio0.congr'
    filter_upwards [hbt.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have hlim := hratio.mul (centering_tail_mean_ratio μ hμ L hmeas hpos hL hmass ha)
  simp only [one_mul] at hlim
  apply hlim.congr'
  filter_upwards [] with n
  field_simp [(hμ.tailFirstMoment_pos (centering μ a n)).ne',
    (hμ.tailFirstMoment_pos (a n)).ne']

private theorem upperStepIntegral_div_scaled_tail_mean (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      (∫ k : ℕ, (if c * centering μ a n < (k : ℝ) - 1 then (k : ℝ) - 1 else 0)
        ∂μ.toMeasure) / tailFirstMoment μ (c * centering μ a n)) atTop (𝓝 1) := by
  let b : ℕ → ℝ := centering μ a
  let q : ℕ → ℝ := fun n => (⌊c * b n⌋₊ : ℝ) + 2
  have hbt : Tendsto b atTop atTop := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hcb : Tendsto (fun n : ℕ => c * b n) atTop atTop := hbt.const_mul_atTop hc
  have hqt : Tendsto q atTop atTop := by
    have hf : Tendsto (fun n : ℕ => (⌊c * b n⌋₊ : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop).comp hcb
    simpa only [q] using tendsto_atTop_add_const_right atTop 2 hf
  have hfloor := tailFirstMoment_floor_add_two_ratio μ hμ hcb
  have htail := offspringTail_div_tailFirstMoment_tendsto_zero μ hμ hqt
  have hlim := hfloor.sub (htail.mul hfloor)
  simp only [zero_mul, sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [hbt.eventually (eventually_gt_atTop (0 : ℝ))] with n hb
  have hcb_nonneg : 0 ≤ c * b n := mul_nonneg hc.le hb.le
  rw [integral_step_gt_eq_tailFirstMoment_sub μ hμ.1 _ hcb_nonneg]
  dsimp only [q]
  rw [sub_div]
  have hTq := hμ.tailFirstMoment_pos ((⌊c * b n⌋₊ : ℝ) + 2)
  have hTcb := hμ.tailFirstMoment_pos (c * b n)
  dsimp only [b]
  field_simp [hTq.ne', hTcb.ne']
  rw [mul_div_mul_left _ _ hTq.ne']

/-- The coefficient-to-centering ratio vanishes at the centering scale. -/
theorem centering_witness_ratio_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => (n : ℝ) * L (centering μ a n) / centering μ a n) atTop (𝓝 0) := by
  have hat := ha.tendsto_atTop hμ
  have hbt := centering_tendsto_atTop μ hμ ha hat
  have hcenter := centering_div_widthScale_tendsto_one μ hμ ha hat
  have hsmall := (witness_div_tailFirstMoment_tendsto_zero μ hμ.1 L hmeas hpos hL hmass).comp hbt
  have hfar := centering_tail_mean_ratio μ hμ L hmeas hpos hL hmass ha
  have hlim := (hcenter.inv₀ one_ne_zero).mul (hsmall.mul hfar)
  simp only [inv_one, zero_mul, mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [hbt.eventually hpos, hbt.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with n hLb hb hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hTa := hμ.tailFirstMoment_pos (a n)
  have hTb := hμ.tailFirstMoment_pos (centering μ a n)
  simp only [Function.comp_def, widthScale]
  field_simp [hb.ne', hLb.ne', hTa.ne', hTb.ne', hnpos.ne']

/-- The normalized upper first moment at every fixed multiple of the centering
scale tends to one. -/
theorem upperTailMean_centering_ratio (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (∫ k : ℕ, (if c * centering μ a n < (k : ℝ) - 1 then (k : ℝ) - 1 else 0) ∂μ.toMeasure) /
        centering μ a n) atTop (𝓝 1) := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  have hat := ha.tendsto_atTop hμ
  have hbt := centering_tendsto_atTop μ hμ ha hat
  have hcenter := centering_div_widthScale_tendsto_one μ hμ ha hat
  have hscale := scaled_centering_tail_mean_ratio μ hμ L hmeas hpos hL hmass ha hc
  have hD := upperStepIntegral_div_scaled_tail_mean μ hμ ha hc
  have hlim := (hcenter.inv₀ one_ne_zero).mul (hscale.mul hD)
  simp only [inv_one, one_mul] at hlim
  apply hlim.congr'
  filter_upwards [hbt.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with n hb hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hTa := hμ.tailFirstMoment_pos (a n)
  have hTb := hμ.tailFirstMoment_pos (c * centering μ a n)
  have hTb' : tailFirstMoment μ (centering μ a n * c) ≠ 0 := by
    simpa only [mul_comm] using hTb.ne'
  simp only [widthScale]
  field_simp [hb.ne', hnpos.ne', hTa.ne', hTb.ne', hTb']

private theorem walkSum_real_eq_coord {m : ℕ} (ω : Fin m → ℕ) (j : ℕ) :
    (walkSum ω j : ℝ) = ∑ i : Fin m, if (i : ℕ) < j then ((ω i : ℝ) - 1) else 0 := by
  unfold walkSum
  push_cast
  rfl

private theorem centered_truncated_mean_zero (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (b D : ℝ) (hD : D = ∫ k : ℕ,
      (if b < (k : ℝ) - 1 then (k : ℝ) - 1 else 0) ∂μ.toMeasure) :
    (∫ k : ℕ, ((if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0) + D) ∂μ.toMeasure) = 0 := by
  let F : ℕ → ℝ := fun k => if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0
  let U : ℕ → ℝ := fun k => if b < (k : ℝ) - 1 then (k : ℝ) - 1 else 0
  have hstep : Integrable (fun k : ℕ => (k : ℝ) - 1) μ.toMeasure :=
    (Law.integrable_natCast_of_critical μ hm).sub (integrable_const 1)
  have hF : Integrable F μ.toMeasure := by
    classical
    convert hstep.indicator
      (show MeasurableSet {k : ℕ | (k : ℝ) - 1 ≤ b} from (Set.to_countable _).measurableSet) using 1
    funext k
    simp [F, Set.indicator]
  have hU : Integrable U μ.toMeasure := by
    classical
    convert hstep.indicator
      (show MeasurableSet {k : ℕ | b < (k : ℝ) - 1} from (Set.to_countable _).measurableSet) using 1
    funext k
    simp [U, Set.indicator]
  have hFU : (fun k => F k + U k) = (fun k : ℕ => (k : ℝ) - 1) := by
    funext k
    by_cases hk : b < (k : ℝ) - 1
    · have hle : ¬(k : ℝ) - 1 ≤ b := not_le.mpr hk
      dsimp only [F, U]
      rw [ite_eq_right hle, ite_eq_left hk, zero_add]
    · have hle : (k : ℝ) - 1 ≤ b := le_of_not_gt hk
      dsimp only [F, U]
      rw [ite_eq_left hle, ite_eq_right hk, add_zero]
  have hmean : (∫ k : ℕ, ((k : ℝ) - 1) ∂μ.toMeasure) = 0 := by
    rw [integral_sub (Law.integrable_natCast_of_critical μ hm) (integrable_const 1),
      Law.integral_natCast_eq_one_of_critical μ hm]
    simp
  change (∫ k, (F k + D) ∂μ.toMeasure) = 0
  rw [integral_add hF (integrable_const D)]
  have hsum : (∫ k, F k ∂μ.toMeasure) + D = 0 := by
    rw [hD]
    change (∫ k, F k ∂μ.toMeasure) + ∫ k, U k ∂μ.toMeasure = 0
    rw [← integral_add hF hU, hFU, hmean]
  simpa using hsum

private theorem centered_truncated_secondMoment_le (μ : PMF ℕ) (b D : ℝ)
    (hmean : (∫ k : ℕ, (if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0) ∂μ.toMeasure) = -D)
    (hb : 1 ≤ b) :
    (∫ k : ℕ, ((if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0) + D) ^ 2 ∂μ.toMeasure) ≤
      ∫ k : ℕ, (if (k : ℝ) - 1 ≤ b then ((k : ℝ) - 1) ^ 2 else 0) ∂μ.toMeasure := by
  let F : ℕ → ℝ := fun k => if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hFbound (k : ℕ) : |F k| ≤ b := by
    dsimp only [F]
    by_cases hk : (k : ℝ) - 1 ≤ b
    · rw [ite_eq_left hk]
      by_cases hk0 : k = 0
      · subst k
        norm_num
        exact hb
      · have hk1 : 1 ≤ k := by omega
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        rw [abs_of_nonneg (by linarith)]
        exact hk
    · simp [hk, hb0]
  have hF : Integrable F μ.toMeasure :=
    Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable b
      (Eventually.of_forall hFbound)
  have hF2 : Integrable (fun k => F k ^ 2) μ.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (b ^ 2)
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hFbound k) 2
  have hmeanF : (∫ k, F k ∂μ.toMeasure) = -D := hmean
  change (∫ k, (F k + D) ^ 2 ∂μ.toMeasure) ≤ ∫ k, (if (k : ℝ) - 1 ≤ b then ((k : ℝ) - 1) ^ 2 else 0) ∂μ.toMeasure
  have hmid : Integrable (fun k => 2 * D * F k) μ.toMeasure := hF.const_mul (2 * D)
  have hpoint : (fun k => (F k + D) ^ 2) = (fun k => F k ^ 2 + 2 * D * F k + D ^ 2) := by
    funext k
    ring
  have h1 : (∫ k, F k ^ 2 + 2 * D * F k + D ^ 2 ∂μ.toMeasure) =
      (∫ k, F k ^ 2 + 2 * D * F k ∂μ.toMeasure) + ∫ _k, D ^ 2 ∂μ.toMeasure :=
    integral_add (hF2.add hmid) (integrable_const _)
  have h2 : (∫ k, F k ^ 2 + 2 * D * F k ∂μ.toMeasure) =
      (∫ k, F k ^ 2 ∂μ.toMeasure) + ∫ k, 2 * D * F k ∂μ.toMeasure :=
    integral_add hF2 hmid
  have h3 : (∫ k, 2 * D * F k ∂μ.toMeasure) = 2 * D * ∫ k, F k ∂μ.toMeasure :=
    integral_const_mul _ _
  have hExpand : (∫ k, (F k + D) ^ 2 ∂μ.toMeasure) =
      (∫ k, F k ^ 2 ∂μ.toMeasure) + 2 * D * (∫ k, F k ∂μ.toMeasure) + D ^ 2 := by
    rw [hpoint, h1, h2, h3, integral_const]
    simp
  rw [hExpand, hmeanF]
  have hsqF : (fun k : ℕ => if (k : ℝ) - 1 ≤ b then ((k : ℝ) - 1) ^ 2 else 0) =
      (fun k => F k ^ 2) := by
    funext k
    simp [F]
  rw [hsqF]
  nlinarith [sq_nonneg D]

private theorem highCutoff_measureReal_le (μ : PMF ℕ) (b : ℝ) (m : ℕ) (_hb : 1 ≤ b) :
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
    change b < (k : ℝ) - 1 at hk
    exact hk.le
  rw [hset]
  calc
    P.real (⋃ i, E i) ≤ ∑ i : Fin m, P.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, stepTail μ b := Finset.sum_le_sum fun i _ => hi i
    _ = (m : ℝ) * stepTail μ b := by simp

private theorem sum_fin_if_const {m j : ℕ} (hj : j ≤ m) (D : ℝ) :
    (∑ i : Fin m, if (i : ℕ) < j then D else 0) = (j : ℝ) * D := by
  classical
  rw [show (∑ i : Fin m, if (i : ℕ) < j then D else 0) =
      ∑ i ∈ Finset.range m, if i < j then D else 0 from by
    exact Fin.sum_univ_eq_sum_range (fun i => if i < j then D else 0) m]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [show (Finset.range m).filter (fun i => i < j) = Finset.range j by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega]
  simp

private theorem original_event_subset_high_or_centered (_μ : PMF ℕ)
    {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) (b D ε : ℝ) :
    {ω : Fin m → ℕ | ∃ j : ℕ, j ≤ m ∧ ε * b <
      |(walkSum ω j : ℝ) + (j : ℝ) / n * b|} ⊆
      {ω : Fin m → ℕ | ∃ i : Fin m, b < (ω i : ℝ) - 1} ∪
        Probability.maxPrefixEvent
          (fun k => (if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0) + D)
          (m := m) (ε * b - |(n : ℝ) * D - b|) := by
  intro ω hω
  by_cases hhigh : ∃ i : Fin m, b < (ω i : ℝ) - 1
  · exact Set.mem_union_left _ hhigh
  · apply Set.mem_union_right
    obtain ⟨j, hjm, hj⟩ := hω
    have hno (i : Fin m) : ¬b < (ω i : ℝ) - 1 := fun hi => hhigh ⟨i, hi⟩
    have htr (i : Fin m) :
        (if (ω i : ℝ) - 1 ≤ b then (ω i : ℝ) - 1 else 0) = (ω i : ℝ) - 1 := by
      rw [ite_eq_left (le_of_not_gt (hno i))]
    have hU : Probability.coordPrefixSum
        (fun k => (if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0) + D) ω j =
        (walkSum ω j : ℝ) + (j : ℝ) * D := by
      let F : ℕ → ℝ := fun k => if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0
      have hsplit (i : Fin m) :
          (if (i : ℕ) < j then F (ω i) + D else 0) =
            (if (i : ℕ) < j then F (ω i) else 0) + (if (i : ℕ) < j then D else 0) := by
        split_ifs <;> simp_all
      change (∑ i : Fin m, if (i : ℕ) < j then F (ω i) + D else 0) = _
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, sum_fin_if_const hjm]
      have hfirst : (∑ i : Fin m, if (i : ℕ) < j then F (ω i) else 0) =
          (walkSum ω j : ℝ) := by
        simp_rw [F, htr]
        exact (walkSum_real_eq_coord ω j).symm
      rw [hfirst]
    refine ⟨j, hjm, ?_⟩
    have hjn : 0 ≤ (j : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hjn1 : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnpos).2 (by exact_mod_cast hjm.trans hmn)
    have hdr : |(j : ℝ) / (n : ℝ) * b - (j : ℝ) * D| ≤ |(n : ℝ) * D - b| := by
      calc
        |(j : ℝ) / (n : ℝ) * b - (j : ℝ) * D| =
            |(j : ℝ) / (n : ℝ) * (b - (n : ℝ) * D)| := by
          congr 1
          field_simp [hnpos.ne']
        _ = ((j : ℝ) / (n : ℝ)) * |b - (n : ℝ) * D| := by
          rw [abs_mul, abs_of_nonneg hjn]
        _ ≤ 1 * |b - (n : ℝ) * D| :=
          mul_le_mul_of_nonneg_right hjn1 (abs_nonneg _)
        _ = |(n : ℝ) * D - b| := by rw [one_mul, abs_sub_comm]
    have htri : |(walkSum ω j : ℝ) + (j : ℝ) / n * b| ≤
        |Probability.coordPrefixSum
          (fun k => (if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0) + D) ω j| +
            |(j : ℝ) / (n : ℝ) * b - (j : ℝ) * D| := by
      rw [hU]
      have heq : (walkSum ω j : ℝ) + (j : ℝ) / n * b =
          ((walkSum ω j : ℝ) + (j : ℝ) * D) +
            ((j : ℝ) / n * b - (j : ℝ) * D) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith

/-- The maximal weak law for the centered Cauchy walk. -/
theorem maximal_weak_law (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
      ((Measure.pi fun _ : Fin m => μ.toMeasure)
        {ω | ∃ j : ℕ, j ≤ m ∧ ε * centering μ a n <
          |(walkSum ω j : ℝ) + (j : ℝ) / n * centering μ a n|}).toReal ≤ ε := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  have hat := ha.tendsto_atTop hμ
  have hbt := centering_tendsto_atTop μ hμ ha hat
  have hr0 := centering_witness_ratio_tendsto_zero μ hμ L hmeas hpos hL hmass ha
  have htail := hbt.eventually (stepTail_le_two_witness μ L hmeas hpos hL hmass)
  have hsecond := hbt.eventually (truncatedSecondMoment_le μ L hmeas hpos hL hmass)
  have hQ0 := upperTailMean_centering_ratio μ hμ ha (show (0 : ℝ) < 1 by norm_num)
  have hQ : Tendsto (fun n : ℕ => (n : ℝ) *
      (∫ k : ℕ, (if centering μ a n < (k : ℝ) - 1 then (k : ℝ) - 1 else 0)
        ∂μ.toMeasure) / centering μ a n) atTop (𝓝 1) := by
    simpa only [one_mul] using hQ0
  have herrlim := (hQ.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
  simp only [sub_self, abs_zero] at herrlim
  have herr := herrlim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  let Cε : ℝ := 2 + 16 / ε ^ 2
  have hCε : 0 < Cε := by dsimp [Cε]; positivity
  have hrSmall := hr0.eventually (Iio_mem_nhds
    (show (0 : ℝ) < ε / (2 * Cε) by positivity))
  filter_upwards [hbt.eventually_ge_atTop 1, hbt.eventually hpos, htail, hsecond,
    herr, hrSmall, eventually_gt_atTop (0 : ℕ)] with n hb hLb htailn hsecondn herrn hrn hn
  intro m hmn
  let b := centering μ a n
  let D := ∫ k : ℕ, (if b < (k : ℝ) - 1 then (k : ℝ) - 1 else 0) ∂μ.toMeasure
  let F : ℕ → ℝ := fun k => if (k : ℝ) - 1 ≤ b then (k : ℝ) - 1 else 0
  let g : ℕ → ℝ := fun k => F k + D
  let r := (n : ℝ) * L b / b
  let P := Measure.pi fun _ : Fin m => μ.toMeasure
  let E : Set (Fin m → ℕ) := {ω | ∃ i : Fin m, b < (ω i : ℝ) - 1}
  let M : Set (Fin m → ℕ) := Probability.maxPrefixEvent g (m := m) (ε * b - |(n : ℝ) * D - b|)
  let O : Set (Fin m → ℕ) := {ω | ∃ j : ℕ, j ≤ m ∧ ε * b <
    |(walkSum ω j : ℝ) + (j : ℝ) / n * b|}
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hDnonneg : 0 ≤ D := by
    dsimp only [D]
    apply integral_nonneg
    intro k
    change 0 ≤ if b < (k : ℝ) - 1 then (k : ℝ) - 1 else 0
    by_cases hk : b < (k : ℝ) - 1
    · rw [ite_eq_left hk]
      exact hbpos.le.trans hk.le
    · simp [hk]
  have hFbound (k : ℕ) : |F k| ≤ b := by
    dsimp only [F]
    by_cases hk : (k : ℝ) - 1 ≤ b
    · rw [ite_eq_left hk]
      by_cases hk0 : k = 0
      · subst k
        norm_num
        exact hb
      · have hk1 : 1 ≤ k := by omega
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        rw [abs_of_nonneg (by linarith)]
        exact hk
    · simp [hk, hbpos.le]
  have hgC (k : ℕ) : |g k| ≤ b + D := by
    calc
      |g k| ≤ |F k| + |D| := abs_add_le _ _
      _ = |F k| + D := by rw [abs_of_nonneg hDnonneg]
      _ ≤ b + D := add_le_add_left (hFbound k) D
  have hFint : Integrable F μ.toMeasure :=
    Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable b
      (Eventually.of_forall hFbound)
  have hg0 : (∫ k, g k ∂μ.toMeasure) = 0 := by
    dsimp only [g, F, D]
    exact centered_truncated_mean_zero μ hμ.1 _ _ rfl
  have hmeanF : (∫ k, F k ∂μ.toMeasure) = -D := by
    have hz := hg0
    change (∫ k, (F k + D) ∂μ.toMeasure) = 0 at hz
    rw [integral_add hFint (integrable_const D), integral_const] at hz
    simp only [smul_eq_mul] at hz
    have huniv : μ.toMeasure.real Set.univ * D = D := by simp
    rw [huniv] at hz
    linarith
  have hdm : |(n : ℝ) * D - b| ≤ ε * b / 2 := by
    have he : |(n : ℝ) * D - b| / b < ε / 2 := by
      have he' := herrn
      change |(n : ℝ) * D / b - 1| < ε / 2 at he'
      have hid : |(n : ℝ) * D - b| / b = |(n : ℝ) * D / b - 1| := by
        calc
          |(n : ℝ) * D - b| / b = |(n : ℝ) * D - b| / |b| := by rw [abs_of_pos hbpos]
          _ = |((n : ℝ) * D - b) / b| := (abs_div _ _).symm
          _ = |(n : ℝ) * D / b - 1| := by
            congr 1
            field_simp [hbpos.ne']
      rw [hid]
      exact he'
    calc
      |(n : ℝ) * D - b| ≤ ε / 2 * b := (div_lt_iff₀ hbpos).mp he |>.le
      _ = ε * b / 2 := by ring
  have hεb : 0 < ε * b := mul_pos hε hbpos
  have ht : 0 < ε * b - |(n : ℝ) * D - b| := by linarith
  have htbound : (ε * b / 2) ^ 2 ≤ (ε * b - |(n : ℝ) * D - b|) ^ 2 := by
    have hlow : ε * b / 2 ≤ ε * b - |(n : ℝ) * D - b| := by linarith
    exact pow_le_pow_left₀ (by positivity) hlow 2
  have hmoment : (∫ k, g k ^ 2 ∂μ.toMeasure) ≤ 4 * b * L b := by
    have hcenter := centered_truncated_secondMoment_le μ b D hmeanF hb
    change (∫ k, g k ^ 2 ∂μ.toMeasure) ≤ _ at hcenter
    apply hcenter.trans
    dsimp only [b] at hsecondn ⊢
    exact hsecondn
  have hK : P.real M ≤ (m : ℝ) * (∫ k, g k ^ 2 ∂μ.toMeasure) /
      (ε * b - |(n : ℝ) * D - b|) ^ 2 := by
    dsimp only [M, P]
    exact Probability.kolmogorov_maximal_iid μ g hg0 hgC ht
  have hnum : (m : ℝ) * (∫ k, g k ^ 2 ∂μ.toMeasure) ≤
      (n : ℝ) * (4 * b * L b) := by
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hnon := integral_nonneg (μ := μ.toMeasure) (fun k => sq_nonneg (g k))
    exact mul_le_mul hmnR hmoment hnon (Nat.cast_nonneg n)
  have hK16 : P.real M ≤ 16 * r / ε ^ 2 := by
    apply hK.trans
    calc
      (m : ℝ) * (∫ k, g k ^ 2 ∂μ.toMeasure) / (ε * b - |(n : ℝ) * D - b|) ^ 2 ≤
          ((n : ℝ) * (4 * b * L b)) / (ε * b / 2) ^ 2 := by
        exact div_le_div₀
          (mul_nonneg (Nat.cast_nonneg n)
            (mul_nonneg (mul_nonneg (by norm_num) hbpos.le) hLb.le))
          hnum (sq_pos_of_pos (div_pos hεb (by norm_num))) htbound
      _ = 16 * r / ε ^ 2 := by
        dsimp only [r]
        field_simp [hbpos.ne', hε.ne']
        ring
  have hE2 : P.real E ≤ 2 * r := by
    have hhigh := highCutoff_measureReal_le μ b m hb
    have htail_nonneg : 0 ≤ L b / b := div_nonneg hLb.le hbpos.le
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    change P.real {ω | ∃ i : Fin m, b < (ω i : ℝ) - 1} ≤ 2 * r
    apply hhigh.trans
    calc
      (m : ℝ) * stepTail μ b ≤ (m : ℝ) * (2 * L b / b) :=
        mul_le_mul_of_nonneg_left htailn (Nat.cast_nonneg m)
      _ ≤ (n : ℝ) * (2 * L b / b) :=
        mul_le_mul_of_nonneg_right hmnR (by positivity)
      _ = 2 * r := by dsimp only [r]; ring
  have hsub : O ⊆ E ∪ M := by
    dsimp only [O, E, M, g, F]
    exact original_event_subset_high_or_centered μ hmn hn b D ε
  have htotal : P.real O ≤ (2 + 16 / ε ^ 2) * r := by
    calc
      P.real O ≤ P.real (E ∪ M) := measureReal_mono hsub
      _ ≤ P.real E + P.real M := measureReal_union_le _ _
      _ ≤ 2 * r + 16 * r / ε ^ 2 := add_le_add hE2 hK16
      _ = (2 + 16 / ε ^ 2) * r := by ring
  change P.real O ≤ ε
  have hsmall : (2 + 16 / ε ^ 2) * r < ε / 2 := by
    have hr : r < ε / (2 * Cε) := hrn
    have hmul := mul_lt_mul_of_pos_left hr hCε
    have hCe : Cε = 2 + 16 / ε ^ 2 := rfl
    rw [hCe] at hmul
    have hid : (2 + 16 / ε ^ 2) * (ε / (2 * (2 + 16 / ε ^ 2))) = ε / 2 := by
      field_simp [hCε.ne']
    rw [hid] at hmul
    exact hmul
  linarith

end CriticalTrees.Cauchy
