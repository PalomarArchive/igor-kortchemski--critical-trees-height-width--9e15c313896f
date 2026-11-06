module

public import CriticalTrees.Cauchy.ExamplesScaleLogPower

/-! # Quantile-uniform scale equivalents in Example 1 -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The implicit equivalent at the centering itself, rather than at the
increment quantile. The proof uses the established far-cutoff comparison. -/
theorem centering_div_nat_tailFirstMoment_self (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => centering μ a n /
      ((n : ℝ) * tailFirstMoment μ (centering μ a n))) atTop (𝓝 1) := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  have hrk := rk_anbn μ hμ L hmeas hpos hL hmass ha
  have hat := ha.tendsto_atTop hμ
  have hbt := hrk.2.2.2.1
  have hab := hrk.2.2.2.2.2.1
  have hc := centering_div_widthScale_tendsto_one μ hμ ha hat
  have hs := ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass
  have hac : ∀ᶠ n : ℕ in atTop, a n ≤ centering μ a n := by
    filter_upwards [hab.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hbt.eventually_gt_atTop 0] with n hn hb
    exact ((div_lt_one hb).mp hn).le
  have hcK : ∀ᶠ n : ℕ in atTop,
      centering μ a n ≤ 4 * (a n * tailFirstMoment μ (a n) / L (a n)) := by
    filter_upwards [hc.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hs.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hat.eventually hpos, hat.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
      with n hcn hsn hLn han hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hTa := hμ.tailFirstMoment_pos (a n)
    change centering μ a n / ((n : ℝ) * tailFirstMoment μ (a n)) < 2 at hcn
    rw [div_lt_iff₀ (mul_pos hnpos hTa)] at hcn
    rw [div_lt_iff₀ han] at hsn
    have hsn' : (n : ℝ) * tailFirstMoment μ (a n) <
        2 * (a n * tailFirstMoment μ (a n) / L (a n)) := by
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ hLn).mpr
      have hmul := mul_lt_mul_of_pos_right hsn hTa
      nlinarith
    linarith
  have hT := tailFirstMoment_ratio_far μ hμ L hmeas hpos hL hmass hat hac hcK
  have hmain := hc.div hT (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [div_one] at hmain
  apply hmain.congr'
  filter_upwards [] with n
  change (centering μ a n / ((n : ℝ) * tailFirstMoment μ (a n))) /
    (tailFirstMoment μ (centering μ a n) / tailFirstMoment μ (a n)) = _
  field_simp [(hμ.tailFirstMoment_pos (a n)).ne',
    (hμ.tailFirstMoment_pos (centering μ a n)).ne']

private theorem stepQuantile_offspring_shift {μ : PMF ℕ} {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) : IsOffspringQuantile μ (fun n => a n + 1) := by
  simpa only [IsOffspringQuantile, IsStepQuantile, stepTail_eq_offspringTail] using ha

/-- Example 1, centering equivalent for every increment quantile. -/
theorem example1_centering (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      (β * (Real.log (n : ℝ)) ^ (-1 - β))) atTop (𝓝 1)) :
    ∀ a : ℕ → ℝ, IsStepQuantile μ a →
      Tendsto (fun n : ℕ => centering μ a n / ((n : ℝ) / (Real.log (n : ℝ)) ^ β))
        atTop (𝓝 1) := by
  intro a ha
  have hb := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hlog := (scale_orders μ hμ ha (stepQuantile_offspring_shift ha)).2.1
  have hp := rpow_ratio_tendsto_one
    ((Real.tendsto_log_atTop.comp hb).eventually_gt_atTop 0)
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 0)
    hlog (-β)
  have hT := (logPower_tailFirstMoment μ hμ hβ hcoeff).comp hb
  have hbase := centering_div_nat_tailFirstMoment_self μ hμ ha
  have hmain := (hbase.mul hT).mul hp
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [hb.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℕ)] with n hbn hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_def]
  rw [Real.rpow_neg (Real.log_pos hbn).le, Real.rpow_neg (Real.log_pos hn1).le]
  field_simp [(hμ.tailFirstMoment_pos (centering μ a n)).ne',
    (Real.rpow_pos_of_pos (Real.log_pos hbn) β).ne',
    (Real.rpow_pos_of_pos (Real.log_pos hn1) β).ne']

/-- Example 1, height equivalent for every offspring quantile. -/
theorem example1_heightScale (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      (β * (Real.log (n : ℝ)) ^ (-1 - β))) atTop (𝓝 1)) :
    ∀ a : ℕ → ℝ, IsOffspringQuantile μ a →
      Tendsto (fun n : ℕ => heightScale μ a n /
        ((Real.log (n : ℝ)) ^ (1 + β) / (1 + β))) atTop (𝓝 1) := by
  intro a ha
  obtain ⟨q, hq⟩ := exists_isStepQuantile μ hμ
  have hb := centering_tendsto_atTop μ hμ hq (hq.tendsto_atTop hμ)
  have hlog := (scale_orders μ hμ hq ha).2.1
  have hp := rpow_ratio_tendsto_one
    ((Real.tendsto_log_atTop.comp hb).eventually_gt_atTop 0)
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 0)
    hlog (1 + β)
  have hV := (example1_scaleIntegral μ hμ hβ hcoeff).comp hb
  have hh := (lem_equiv μ hμ hq ha).2.2.1
  have hmain := (hh.mul hV).mul hp
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [hb.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℕ),
    hb.eventually ((scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary).eventually_gt_atTop 0)]
    with n hbn hn hVn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_def]
  field_simp [hVn.ne', (Real.rpow_pos_of_pos (Real.log_pos hbn) (1 + β)).ne',
    (Real.rpow_pos_of_pos (Real.log_pos hn1) (1 + β)).ne',
    (show 1 + β ≠ 0 by linarith)]

end CriticalTrees.Cauchy
