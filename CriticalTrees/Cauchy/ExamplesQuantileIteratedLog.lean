module

public import CriticalTrees.Cauchy.ExamplesScaleIteratedLog
public import CriticalTrees.Cauchy.ExamplesQuantileLogPower

/-! # Quantile-uniform scale equivalents in Example 2 -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

private theorem offspring_shift_for_examples {μ : PMF ℕ} {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) : IsOffspringQuantile μ (fun n => a n + 1) := by
  simpa only [IsOffspringQuantile, IsStepQuantile, stepTail_eq_offspringTail] using ha

/-- Example 2, centering equivalent for every increment quantile. -/
theorem example2_centering (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {k : ℕ} (hk : 2 ≤ k)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      iteratedLogCoefficient k n) atTop (𝓝 1)) :
    ∀ a : ℕ → ℝ, IsStepQuantile μ a →
      Tendsto (fun n : ℕ => centering μ a n / ((n : ℝ) / iteratedLog k n))
        atTop (𝓝 1) := by
  intro a ha
  have hb := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hlog := (scale_orders μ hμ ha (offspring_shift_for_examples ha)).2.1
  have hnTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hiter := iteratedLog_ratio_tendsto_one hb hnTop hlog (by omega : 1 ≤ k)
  have hi := hiter.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [inv_div, inv_one] at hi
  have hT := (iteratedLog_tailFirstMoment μ hμ (by omega : 1 ≤ k) hcoeff).comp hb
  have hbase := centering_div_nat_tailFirstMoment_self μ hμ ha
  have hmain := (hbase.mul hT).mul hi
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [hb.eventually (iteratedLog_eventually_pos k),
    hnTop.eventually (iteratedLog_eventually_pos k)] with n hbn hnn
  simp only [Function.comp_def]
  field_simp [(hμ.tailFirstMoment_pos (centering μ a n)).ne', hbn.ne', hnn.ne']

/-- Example 2, height equivalent for every offspring quantile. -/
theorem example2_heightScale (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {k : ℕ} (hk : 2 ≤ k)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      iteratedLogCoefficient k n) atTop (𝓝 1)) :
    ∀ a : ℕ → ℝ, IsOffspringQuantile μ a →
      Tendsto (fun n : ℕ => heightScale μ a n /
        (Real.log (n : ℝ) * iteratedLog k n)) atTop (𝓝 1) := by
  intro a ha
  obtain ⟨q, hq⟩ := exists_isStepQuantile μ hμ
  have hb := centering_tendsto_atTop μ hμ hq (hq.tendsto_atTop hμ)
  have hlog := (scale_orders μ hμ hq ha).2.1
  have hnTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hiter := iteratedLog_ratio_tendsto_one hb hnTop hlog (by omega : 1 ≤ k)
  have hV := (example2_scaleIntegral μ hμ hk hcoeff).comp hb
  have hh := (lem_equiv μ hμ hq ha).2.2.1
  have hmain := (hh.mul hV).mul (hlog.mul hiter)
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [hb.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℕ),
    hb.eventually (iteratedLog_eventually_pos k), hnTop.eventually (iteratedLog_eventually_pos k),
    hb.eventually ((scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary).eventually_gt_atTop 0)]
    with n hbn hn hkb hkn hVn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_def]
  field_simp [hVn.ne', (Real.log_pos hbn).ne', (Real.log_pos hn1).ne', hkb.ne', hkn.ne']

end CriticalTrees.Cauchy
