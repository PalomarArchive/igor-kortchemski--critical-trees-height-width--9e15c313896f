module

public import CriticalTrees.Cauchy.QuantileExistence
public import CriticalTrees.Cauchy.ScaleKeyProofs
public import CriticalTrees.Law.SizeSupport
public import CriticalTrees.Tree.Geometry
import Mathlib.Tactic

/-! # The height-width product for local Cauchy trees -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Cauchy

private theorem offspringQuantile_add_one (μ : PMF ℕ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) : IsOffspringQuantile μ (fun n => a n + 1) := by
  unfold IsStepQuantile at ha
  change Tendsto (fun n : ℕ => (n : ℝ) * offspringTail μ (a n + 1)) atTop (𝓝 1)
  simpa only [stepTail_eq_offspringTail] using ha

private theorem centering_tail_mean_ratio_for_product (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => tailFirstMoment μ (centering μ a n) / tailFirstMoment μ (a n))
      atTop (𝓝 1) := by
  have hat := ha.tendsto_atTop hμ
  have hbt := centering_tendsto_atTop μ hμ ha hat
  have hab := (rk_anbn μ hμ L hmeas hpos hL hmass ha).2.2.2.2.2.1
  have hac : ∀ᶠ n : ℕ in atTop, a n ≤ centering μ a n := by
    have hlt := hab.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hlt, hbt.eventually_gt_atTop 0] with n hn hb
    exact ((div_lt_one hb).mp hn).le
  have hscale := ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass
  have hcenter := centering_div_widthScale_tendsto_one μ hμ ha hat
  have hcK : ∀ᶠ n : ℕ in atTop,
      centering μ a n ≤ 4 * (a n * tailFirstMoment μ (a n) / L (a n)) := by
    have hcenter2 := hcenter.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    have hscale2 := hscale.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [hcenter2, hscale2, hat.eventually hpos,
      hat.eventually_gt_atTop 0, eventually_gt_atTop 0]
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

private theorem height_width_scales_eventually_pos (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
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

private theorem height_width_scale_product_le (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} {a' : ℕ → ℝ} (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      heightScale μ a' n * widthScale μ a' n ≤ C * ((n : ℝ) * Real.log n) := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  have hat := ha.tendsto_atTop hμ
  have hbTop := centering_tendsto_atTop μ hμ ha hat
  have hbStepRatio := (lem_equiv μ hμ ha ha').1
  have hbRatio := (lem_equiv μ hμ ha ha').2.1
  have hhRatio := (lem_equiv μ hμ ha ha').2.2.1
  have hT := centering_tail_mean_ratio_for_product μ hμ L hmeas hpos hL hmass ha
  have hbn : ∀ᶠ n : ℕ in atTop, centering μ a n ≤ n := by
    have hsmall := (scale_orders μ hμ ha ha').1.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    exact ((div_lt_one hnR).mp hn).le
  obtain ⟨C, hC⟩ := scale_product_le μ hμ hbTop hbStepRatio hT hbn
  refine ⟨4 * C, ?_⟩
  have hwRatio := hbRatio.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at hwRatio
  have hh := hhRatio.eventually
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  have hw := hwRatio.eventually
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  have hVTop := (scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary).comp hbTop
  filter_upwards [hC, hh, hw, hbTop.eventually_gt_atTop 0, hVTop.eventually_gt_atTop 0]
    with n hprod hhn hwn hb hV
  have hwpos : 0 < widthScale μ a' n := (div_pos_iff_of_pos_right hb).mp hwn.1
  have hhupper := (div_lt_iff₀ hV).mp hhn.2
  have hwupper := (div_lt_iff₀ hb).mp hwn.2
  calc
    heightScale μ a' n * widthScale μ a' n ≤
        (2 * scaleIntegral μ (centering μ a n)) * (2 * centering μ a n) :=
      mul_le_mul hhupper.le hwupper.le hwpos.le (mul_nonneg (by norm_num) hV.le)
    _ = 4 * (centering μ a n * scaleIntegral μ (centering μ a n)) := by ring
    _ ≤ 4 * (C * ((n : ℝ) * Real.log n)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = (4 * C) * ((n : ℝ) * Real.log n) := by ring

/-- The height-width product is `O_P(n log n)` once both normalized height and
width are known to converge in probability to one. -/
theorem cor_hw_of_limits (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (hlim : ∀ (a : ℕ → ℝ), IsOffspringQuantile μ a → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (Law.sizeLaw μ n
        {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (Law.sizeLaw μ n
        {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (Law.sizeLaw μ n {t : PlaneTree |
        K * ((n : ℝ) * Real.log (n : ℝ)) < (t.height : ℝ) * (t.width : ℝ)}).toReal ≤ δ := by
  obtain ⟨a, ha⟩ := exists_isStepQuantile μ hμ
  let a' : ℕ → ℝ := fun n => a n + 1
  have ha' : IsOffspringQuantile μ a' := offspringQuantile_add_one μ ha
  obtain ⟨C, hC⟩ := height_width_scale_product_le μ hμ ha ha'
  obtain ⟨hHlim, hWlim⟩ := hlim a' ha' 1 zero_lt_one
  intro δ hδ
  refine ⟨4 * C + 1, ?_⟩
  have hHsmall := hHlim.eventually
    (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))
  have hWsmall := hWlim.eventually
    (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))
  filter_upwards [hC, height_width_scales_eventually_pos μ hμ ha ha', hHsmall, hWsmall,
    eventually_ge_atTop 1] with n hCn hpos hHn hWn hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hsub : {t : PlaneTree |
      (4 * C + 1) * ((n : ℝ) * Real.log n) < (t.height : ℝ) * (t.width : ℝ)} ⊆
      {t : PlaneTree | 1 ≤ |(t.height : ℝ) / heightScale μ a' n - 1|} ∪
      {t : PlaneTree | 1 ≤ |(t.width : ℝ) / widthScale μ a' n - 1|} := by
    intro t ht
    by_contra hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hbad
    have hHratio : (t.height : ℝ) / heightScale μ a' n < 2 := by
      have := (abs_lt.mp hbad.1).2
      linarith
    have hWratio : (t.width : ℝ) / widthScale μ a' n < 2 := by
      have := (abs_lt.mp hbad.2).2
      linarith
    have hHt : (t.height : ℝ) < 2 * heightScale μ a' n :=
      (div_lt_iff₀ hpos.1).mp hHratio
    have hWt : (t.width : ℝ) < 2 * widthScale μ a' n :=
      (div_lt_iff₀ hpos.2).mp hWratio
    have hHW : (t.height : ℝ) * (t.width : ℝ) ≤
        4 * (heightScale μ a' n * widthScale μ a' n) := by
      calc
        (t.height : ℝ) * (t.width : ℝ) ≤
            (2 * heightScale μ a' n) * (2 * widthScale μ a' n) :=
          mul_le_mul hHt.le hWt.le (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hpos.1.le)
        _ = 4 * (heightScale μ a' n * widthScale μ a' n) := by ring
    change (4 * C + 1) * ((n : ℝ) * Real.log n) <
      (t.height : ℝ) * (t.width : ℝ) at ht
    have hscaled := mul_le_mul_of_nonneg_left hCn (show (0 : ℝ) ≤ 4 by norm_num)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hlog]
  have hmeasure := (measure_mono hsub).trans
    (measure_union_le (μ := Law.sizeLaw μ n) _ _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Law.sizeLaw_apply_ne_top μ n _, Law.sizeLaw_apply_ne_top μ n _⟩)
    hmeasure
  rw [ENNReal.toReal_add (Law.sizeLaw_apply_ne_top μ n _) (Law.sizeLaw_apply_ne_top μ n _)] at hreal
  linarith only [hreal, hHn, hWn]

end CriticalTrees.Cauchy
