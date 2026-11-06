module

public import CriticalTrees.Cauchy.Examples
public import CriticalTrees.Cauchy.Example3
public import CriticalTrees.Cauchy.KeyMainStatements

import Mathlib.Tactic

/-! # Height-width products in the three explicit Cauchy examples

The first two products have tight stochastic order `n log n`; the third is
little-`o` of that scale.  The probability arguments are shared and use only
concentration around the height and width scales and the deterministic order of
their product.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Cauchy

/-- Uniform upper-tail bounds expressing `Height · Width = O_P(n log n)`. -/
def HeightWidthProductIsBigO (μ : PMF ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
    (Law.sizeLaw μ n {t : PlaneTree |
      K * ((n : ℝ) * Real.log (n : ℝ)) < (t.height : ℝ) * (t.width : ℝ)}).toReal ≤ δ

/-- Uniform lower-tail bounds expressing the `Ω_P(n log n)` half of `Θ_P`. -/
def HeightWidthProductIsBigOmega (μ : PMF ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (Law.sizeLaw μ n {t : PlaneTree |
      (t.height : ℝ) * (t.width : ℝ) < c * ((n : ℝ) * Real.log (n : ℝ))}).toReal ≤ δ

/-- `Height · Width = Θ_P(n log n)`. -/
def HeightWidthProductIsTheta (μ : PMF ℕ) : Prop :=
  HeightWidthProductIsBigO μ ∧ HeightWidthProductIsBigOmega μ

/-- `Height · Width = o_P(n log n)`, using nonnegative deviation events. -/
def HeightWidthProductIsLittleO (μ : PMF ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
    (Law.sizeLaw μ n {t : PlaneTree |
      ε * ((n : ℝ) * Real.log (n : ℝ)) ≤ (t.height : ℝ) * (t.width : ℝ)}).toReal)
    atTop (𝓝 0)

private theorem product_scales_eventually_pos (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} {a' : ℕ → ℝ} (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') :
    ∀ᶠ n : ℕ in atTop, 0 < heightScale μ a' n ∧ 0 < widthScale μ a' n := by
  have hbTop := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hVTop := (scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary).comp hbTop
  have hh := (lem_equiv μ hμ ha ha').2.2.1.eventually
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  have hwRatio := (lem_equiv μ hμ ha ha').2.1.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at hwRatio
  have hw := hwRatio.eventually
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hh, hw, hbTop.eventually_gt_atTop 0, hVTop.eventually_gt_atTop 0]
    with n hhn hwn hb hV
  exact ⟨(div_pos_iff_of_pos_right hV).mp hhn.1,
    (div_pos_iff_of_pos_right hb).mp hwn.1⟩

private theorem lower_tail_of_scale_equivalent (μ : PMF ℕ) {a : ℕ → ℝ}
    (hlim : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (Law.sizeLaw μ n
        {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (Law.sizeLaw μ n
        {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal) atTop (𝓝 0))
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < heightScale μ a n ∧ 0 < widthScale μ a n)
    {C : ℝ} (hC : 0 < C)
    (hscale : Tendsto (fun n : ℕ => (heightScale μ a n * widthScale μ a n) /
      (C * ((n : ℝ) * Real.log (n : ℝ)))) atTop (𝓝 1)) :
    HeightWidthProductIsBigOmega μ := by
  obtain ⟨hHlim, hWlim⟩ := hlim (1 / 2) (by norm_num)
  intro δ hδ
  refine ⟨C / 8, by positivity, ?_⟩
  have hHsmall := hHlim.eventually
    (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))
  have hWsmall := hWlim.eventually
    (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))
  have hscaleLower := hscale.eventually
    (Ioi_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
  filter_upwards [hpos, hscaleLower, hHsmall, hWsmall, eventually_ge_atTop 2]
    with n hn hscaleN hHn hWn hn2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs : 0 < (n : ℝ) * Real.log (n : ℝ) :=
    mul_pos (zero_lt_one.trans hn1) (Real.log_pos hn1)
  have hden : 0 < C * ((n : ℝ) * Real.log (n : ℝ)) := mul_pos hC hs
  have hp : (1 / 2 : ℝ) * (C * ((n : ℝ) * Real.log (n : ℝ))) <
      heightScale μ a n * widthScale μ a n := (lt_div_iff₀ hden).mp hscaleN
  have hsub : {t : PlaneTree | (t.height : ℝ) * (t.width : ℝ) <
      (C / 8) * ((n : ℝ) * Real.log (n : ℝ))} ⊆
      {t : PlaneTree | (1 / 2 : ℝ) ≤ |(t.height : ℝ) / heightScale μ a n - 1|} ∪
      {t : PlaneTree | (1 / 2 : ℝ) ≤ |(t.width : ℝ) / widthScale μ a n - 1|} := by
    intro t ht
    by_contra hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hbad
    have hHratio : (1 / 2 : ℝ) < (t.height : ℝ) / heightScale μ a n := by
      have := (abs_lt.mp hbad.1).1
      linarith
    have hWratio : (1 / 2 : ℝ) < (t.width : ℝ) / widthScale μ a n := by
      have := (abs_lt.mp hbad.2).1
      linarith
    have hHt : (1 / 2 : ℝ) * heightScale μ a n < (t.height : ℝ) :=
      (lt_div_iff₀ hn.1).mp hHratio
    have hWt : (1 / 2 : ℝ) * widthScale μ a n < (t.width : ℝ) :=
      (lt_div_iff₀ hn.2).mp hWratio
    have hHW : ((1 / 2 : ℝ) * heightScale μ a n) * ((1 / 2 : ℝ) * widthScale μ a n) ≤
        (t.height : ℝ) * (t.width : ℝ) :=
      mul_le_mul hHt.le hWt.le (mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) hn.2.le)
        ((mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) hn.1.le).trans hHt.le)
    change (t.height : ℝ) * (t.width : ℝ) <
      (C / 8) * ((n : ℝ) * Real.log (n : ℝ)) at ht
    nlinarith
  have hmeasure := (measure_mono hsub).trans
    (measure_union_le (μ := Law.sizeLaw μ n) _ _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Law.sizeLaw_apply_ne_top μ n _, Law.sizeLaw_apply_ne_top μ n _⟩)
    hmeasure
  rw [ENNReal.toReal_add (Law.sizeLaw_apply_ne_top μ n _) (Law.sizeLaw_apply_ne_top μ n _)] at hreal
  linarith only [hreal, hHn, hWn]

private theorem littleO_of_scale_littleO (μ : PMF ℕ) {a : ℕ → ℝ}
    (hlim : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (Law.sizeLaw μ n
        {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (Law.sizeLaw μ n
        {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal) atTop (𝓝 0))
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < heightScale μ a n ∧ 0 < widthScale μ a n)
    (hscale : Asymptotics.IsLittleO atTop (fun n : ℕ => heightScale μ a n * widthScale μ a n)
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))) :
    HeightWidthProductIsLittleO μ := by
  obtain ⟨hHlim, hWlim⟩ := hlim 1 zero_lt_one
  have hsum := hHlim.add hWlim
  simp only [add_zero] at hsum
  intro ε hε
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hsum
  filter_upwards [hscale.bound (show 0 < ε / 4 by positivity), hpos, eventually_ge_atTop 2]
    with n hscaleN hn hn2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs : 0 < (n : ℝ) * Real.log (n : ℝ) :=
    mul_pos (zero_lt_one.trans hn1) (Real.log_pos hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hn.1 hn.2), abs_of_pos hs] at hscaleN
  have hsub : {t : PlaneTree | ε * ((n : ℝ) * Real.log (n : ℝ)) ≤
      (t.height : ℝ) * (t.width : ℝ)} ⊆
      {t : PlaneTree | 1 ≤ |(t.height : ℝ) / heightScale μ a n - 1|} ∪
      {t : PlaneTree | 1 ≤ |(t.width : ℝ) / widthScale μ a n - 1|} := by
    intro t ht
    by_contra hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hbad
    have hHratio : (t.height : ℝ) / heightScale μ a n < 2 := by
      have := (abs_lt.mp hbad.1).2
      linarith
    have hWratio : (t.width : ℝ) / widthScale μ a n < 2 := by
      have := (abs_lt.mp hbad.2).2
      linarith
    have hHt : (t.height : ℝ) < 2 * heightScale μ a n :=
      (div_lt_iff₀ hn.1).mp hHratio
    have hWt : (t.width : ℝ) < 2 * widthScale μ a n :=
      (div_lt_iff₀ hn.2).mp hWratio
    have hHW : (t.height : ℝ) * (t.width : ℝ) ≤
        (2 * heightScale μ a n) * (2 * widthScale μ a n) :=
      mul_le_mul hHt.le hWt.le (Nat.cast_nonneg _) (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hn.1.le)
    change ε * ((n : ℝ) * Real.log (n : ℝ)) ≤
      (t.height : ℝ) * (t.width : ℝ) at ht
    nlinarith
  have hmeasure := (measure_mono hsub).trans
    (measure_union_le (μ := Law.sizeLaw μ n) _ _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Law.sizeLaw_apply_ne_top μ n _, Law.sizeLaw_apply_ne_top μ n _⟩)
    hmeasure
  rw [ENNReal.toReal_add (Law.sizeLaw_apply_ne_top μ n _) (Law.sizeLaw_apply_ne_top μ n _)] at hreal
  exact hreal

private theorem stepQuantile_offspring_shift_product {μ : PMF ℕ} {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) : IsOffspringQuantile μ (fun n => a n + 1) := by
  simpa only [IsOffspringQuantile, IsStepQuantile, stepTail_eq_offspringTail] using ha

/-- Example 1: the `O_P(n log n)` half of the product order. -/
theorem example1_heightWidthProduct_isBigO (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    HeightWidthProductIsBigO μ := key_cor_hw μ hμ

/-- Example 1: the uniform lower-tail half of `Height · Width = Θ_P(n log n)`. -/
theorem example1_heightWidthProduct_isBigOmega (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      (β * (Real.log (n : ℝ)) ^ (-1 - β))) atTop (𝓝 1)) :
    HeightWidthProductIsBigOmega μ := by
  obtain ⟨q, hq⟩ := exists_isStepQuantile μ hμ
  let a : ℕ → ℝ := fun n => q n + 1
  have ha : IsOffspringQuantile μ a := stepQuantile_offspring_shift_product hq
  have hh := example1_heightScale μ hμ hβ hcoeff a ha
  have hc := example1_centering μ hμ hβ hcoeff q hq
  have hw := (lem_equiv μ hμ hq ha).2.1.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at hw
  have hmain := (hh.mul hw).mul hc
  simp only [one_mul] at hmain
  apply lower_tail_of_scale_equivalent μ (a := a) (fun ε hε => thm_heightCauchy μ hμ ha hε)
    (product_scales_eventually_pos μ hμ hq ha)
    (C := 1 / (1 + β)) (one_div_pos.mpr (by linarith))
  apply hmain.congr'
  have hbTop := centering_tendsto_atTop μ hμ hq (hq.tendsto_atTop hμ)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hbTop.eventually_gt_atTop 0] with n hn hb
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hβ1 : 1 + β ≠ 0 := by positivity
  have hpowβ : (Real.log (n : ℝ)) ^ β ≠ 0 := (Real.rpow_pos_of_pos hlog β).ne'
  have hpow1β : (Real.log (n : ℝ)) ^ (1 + β) ≠ 0 :=
    (Real.rpow_pos_of_pos hlog (1 + β)).ne'
  field_simp [hb.ne']
  rw [show 1 + β = β + 1 by ring, Real.rpow_add hlog, Real.rpow_one]
  ring

/-- Example 1: `Height · Width = Θ_P(n log n)`. -/
theorem example1_heightWidthProduct_isTheta (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      (β * (Real.log (n : ℝ)) ^ (-1 - β))) atTop (𝓝 1)) :
    HeightWidthProductIsTheta μ :=
  ⟨example1_heightWidthProduct_isBigO μ hμ,
    example1_heightWidthProduct_isBigOmega μ hμ hβ hcoeff⟩

/-- Example 2: the `O_P(n log n)` half of the product order. -/
theorem example2_heightWidthProduct_isBigO (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    HeightWidthProductIsBigO μ := key_cor_hw μ hμ

/-- Example 2: the uniform lower-tail half of `Height · Width = Θ_P(n log n)`. -/
theorem example2_heightWidthProduct_isBigOmega (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {k : ℕ} (hk : 2 ≤ k)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      iteratedLogCoefficient k n) atTop (𝓝 1)) :
    HeightWidthProductIsBigOmega μ := by
  obtain ⟨q, hq⟩ := exists_isStepQuantile μ hμ
  let a : ℕ → ℝ := fun n => q n + 1
  have ha : IsOffspringQuantile μ a := stepQuantile_offspring_shift_product hq
  have hh := example2_heightScale μ hμ hk hcoeff a ha
  have hc := example2_centering μ hμ hk hcoeff q hq
  have hw := (lem_equiv μ hμ hq ha).2.1.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at hw
  have hmain := (hh.mul hw).mul hc
  simp only [one_mul] at hmain
  apply lower_tail_of_scale_equivalent μ (a := a) (fun ε hε => thm_heightCauchy μ hμ ha hε)
    (product_scales_eventually_pos μ hμ hq ha) (C := 1) zero_lt_one
  apply hmain.congr'
  have hbTop := centering_tendsto_atTop μ hμ hq (hq.tendsto_atTop hμ)
  have hnTop := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hbTop.eventually_gt_atTop 0,
    hnTop.eventually (iteratedLog_eventually_pos k)] with n hn hb hiter
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  field_simp [hlog.ne', hiter.ne', hb.ne']

/-- Example 2: `Height · Width = Θ_P(n log n)`. -/
theorem example2_heightWidthProduct_isTheta (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {k : ℕ} (hk : 2 ≤ k)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      iteratedLogCoefficient k n) atTop (𝓝 1)) :
    HeightWidthProductIsTheta μ :=
  ⟨example2_heightWidthProduct_isBigO μ hμ,
    example2_heightWidthProduct_isBigOmega μ hμ hk hcoeff⟩

/-- Example 3: `Height · Width = o_P(n log n)`. -/
theorem example3_heightWidthProduct_isLittleO (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / example3Coefficient β n)
      atTop (𝓝 1)) :
    HeightWidthProductIsLittleO μ := by
  obtain ⟨q, hq⟩ := exists_isStepQuantile μ hμ
  let a : ℕ → ℝ := fun n => q n + 1
  have ha : IsOffspringQuantile μ a := stepQuantile_offspring_shift_product hq
  have hh := (lem_equiv μ hμ hq ha).2.2.1
  have hw := (lem_equiv μ hμ hq ha).2.1.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at hw
  have hbase := example3_centering_mul_scaleIntegral_isLittleO μ hμ hβ hβ1 hcoeff q hq
  have hbigh := Asymptotics.isBigO_const_of_tendsto hh (one_ne_zero : (1 : ℝ) ≠ 0)
  have hbigw := Asymptotics.isBigO_const_of_tendsto hw (one_ne_zero : (1 : ℝ) ≠ 0)
  have hbig := hbigh.mul hbigw
  simp only [one_mul] at hbig
  have hsmall := hbase.mul_isBigO hbig
  have hbTop := centering_tendsto_atTop μ hμ hq (hq.tendsto_atTop hμ)
  have hVTop := (scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary).comp hbTop
  have hscale : Asymptotics.IsLittleO atTop (fun n : ℕ => heightScale μ a n * widthScale μ a n)
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
    apply hsmall.congr'
    · filter_upwards [hbTop.eventually_gt_atTop 0, hVTop.eventually_gt_atTop 0] with n hb hV
      change 0 < scaleIntegral μ (centering μ q n) at hV
      field_simp [hb.ne', hV.ne']
    · exact Eventually.of_forall fun n => mul_one _
  exact littleO_of_scale_littleO μ (a := a) (fun ε hε => thm_heightCauchy μ hμ ha hε)
    (product_scales_eventually_pos μ hμ hq ha) hscale

end CriticalTrees.Cauchy
