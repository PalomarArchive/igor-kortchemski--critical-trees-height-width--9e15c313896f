module

public import CriticalTrees.Cauchy.RealTail
public import CriticalTrees.Cauchy.LocalCauchy
public import CriticalTrees.Cauchy.TailMeanPositive
public import CriticalTrees.Cauchy.TailMeanSlowVariation
import Mathlib.Tactic

/-! # Quantile sequences associated with the real upper tails -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Real offspring tails are antitone. -/
theorem antitone_offspringTail (μ : PMF ℕ) : Antitone (offspringTail μ) := by
  intro x y hxy
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro k hk
  exact hxy.trans hk

/-- Real walk-increment tails are antitone. -/
theorem antitone_stepTail (μ : PMF ℕ) : Antitone (stepTail μ) := by
  intro x y hxy
  rw [stepTail_eq_offspringTail, stepTail_eq_offspringTail]
  exact antitone_offspringTail μ (by linarith)

/-- Eventual support makes every real offspring tail strictly positive. -/
theorem IsLocalCauchy.offspringTail_pos {μ : PMF ℕ} (hμ : IsLocalCauchy μ) (x : ℝ) :
    0 < offspringTail μ x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hμ.eventually_support
  let k : ℕ := max N (Nat.ceil x)
  have hkN : N ≤ k := le_max_left _ _
  have hkx : x ≤ (k : ℝ) := (Nat.le_ceil x).trans (by
    exact_mod_cast le_max_right N (Nat.ceil x))
  have hatom : 0 < (μ k).toReal :=
    ENNReal.toReal_pos (hN k hkN) (μ.apply_ne_top k)
  apply hatom.trans_le
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← μ.toMeasure_apply_singleton k (measurableSet_singleton k)]
  apply measure_mono
  intro j hj
  simp only [Set.mem_singleton_iff] at hj
  subst j
  exact hkx

/-- Every real walk-increment tail is strictly positive. -/
theorem IsLocalCauchy.stepTail_pos {μ : PMF ℕ} (hμ : IsLocalCauchy μ) (x : ℝ) :
    0 < stepTail μ x := by
  rw [stepTail_eq_offspringTail]
  exact hμ.offspringTail_pos (x + 1)

private theorem tendsto_atTop_of_quantile {t : ℝ → ℝ} (ht : Antitone t)
    (htpos : ∀ x, 0 < t x) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * t (a n)) atTop (𝓝 1)) :
    Tendsto a atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  by_contra h
  push Not at h
  have hfreq : ∃ᶠ n : ℕ in atTop, a n ≤ M := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hna⟩ := h N
    exact ⟨n, hn, hna.le⟩
  have hprod : Tendsto (fun n : ℕ => (n : ℝ) * t M) atTop atTop := by
    simpa only [mul_comm] using
      Tendsto.const_mul_atTop (htpos M) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlarge := hprod.eventually_ge_atTop 2
  have hsmall := ha.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨n, hna, hnlarge, hnsmall⟩ := (hfreq.and_eventually (hlarge.and hsmall)).exists
  have hmono : (n : ℝ) * t M ≤ (n : ℝ) * t (a n) :=
    mul_le_mul_of_nonneg_left (ht hna) (Nat.cast_nonneg n)
  linarith

/-- Step quantiles diverge to infinity. -/
theorem IsStepQuantile.tendsto_atTop {μ : PMF ℕ} {a : ℕ → ℝ} (hμ : IsLocalCauchy μ)
    (ha : IsStepQuantile μ a) : Tendsto a atTop atTop :=
  tendsto_atTop_of_quantile (antitone_stepTail μ) hμ.stepTail_pos ha

/-- Offspring quantiles diverge to infinity. -/
theorem IsOffspringQuantile.tendsto_atTop {μ : PMF ℕ} {a : ℕ → ℝ} (hμ : IsLocalCauchy μ)
    (ha : IsOffspringQuantile μ a) : Tendsto a atTop atTop :=
  tendsto_atTop_of_quantile (antitone_offspringTail μ) hμ.offspringTail_pos ha

private theorem quantile_mul_witness_div_tendsto_one {t : ℝ → ℝ} (L : ℝ → ℝ)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (htpos : ∀ x, 0 < t x) {a : ℕ → ℝ}
    (haTop : Tendsto a atTop atTop)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * t (a n)) atTop (𝓝 1))
    (htail : Tendsto (fun x : ℝ => x * t x / L x) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * L (a n) / a n) atTop (𝓝 1) := by
  have htaila := htail.comp haTop
  have hmain := ha.div htaila (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [div_one] at hmain
  apply hmain.congr'
  filter_upwards [haTop.eventually hpos, haTop.eventually_gt_atTop 0] with n hLn han
  change (n : ℝ) * t (a n) / (a n * t (a n) / L (a n)) = _
  field_simp [hLn.ne', han.ne', (htpos (a n)).ne']

/-- The local-mass witness evaluated along a step quantile recovers its scale. -/
theorem IsStepQuantile.mul_witness_div_tendsto_one {μ : PMF ℕ} {a : ℕ → ℝ}
    (hμ : IsLocalCauchy μ) (ha : IsStepQuantile μ a) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    Tendsto (fun n : ℕ => (n : ℝ) * L (a n) / a n) atTop (𝓝 1) :=
  quantile_mul_witness_div_tendsto_one L hpos hμ.stepTail_pos (ha.tendsto_atTop hμ) ha
    (stepTail_mul_div_tendsto_one μ L hmeas hpos hL hmass)

/-- The local-mass witness evaluated along an offspring quantile recovers its scale. -/
theorem IsOffspringQuantile.mul_witness_div_tendsto_one {μ : PMF ℕ} {a : ℕ → ℝ}
    (hμ : IsLocalCauchy μ) (ha : IsOffspringQuantile μ a) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    Tendsto (fun n : ℕ => (n : ℝ) * L (a n) / a n) atTop (𝓝 1) :=
  quantile_mul_witness_div_tendsto_one L hpos hμ.offspringTail_pos (ha.tendsto_atTop hμ) ha
    (offspringTail_mul_div_tendsto_one μ L hmeas hpos hL hmass)

/-- Two offspring quantiles have the same asymptotic scale. -/
theorem offspringQuantile_ratio_tendsto_one {μ : PMF ℕ} {a b : ℕ → ℝ}
    (hμ : IsLocalCauchy μ) (ha : IsOffspringQuantile μ a) (hb : IsOffspringQuantile μ b) :
    Tendsto (fun n : ℕ => a n / b n) atTop (𝓝 1) := by
  have haTop := ha.tendsto_atTop hμ
  have hbTop := hb.tendsto_atTop hμ
  have htailpos := hμ.offspringTail_pos
  obtain ⟨hm, L, hmeas, hpos, hL, hmass⟩ := hμ
  have hbPos : ∀ᶠ n : ℕ in atTop, 0 < b n := hbTop.eventually_gt_atTop 0
  have hscaled : ∀ {lam : ℝ}, 0 < lam →
      Tendsto (fun n : ℕ => (n : ℝ) * offspringTail μ (lam * b n)) atTop (𝓝 lam⁻¹) := by
    intro lam hlam
    have hratio := (offspringTail_ratio_tendsto μ L hmeas hpos hL hmass hlam).comp hbTop
    have hmain := hb.mul hratio
    simp only [Function.comp_def, one_mul] at hmain
    apply hmain.congr'
    filter_upwards [] with n
    field_simp [(htailpos (b n)).ne']
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hevent
  have hfreq : ∃ᶠ n : ℕ in atTop, ε ≤ dist (a n / b n) 1 := by
    simpa only [not_lt] using (not_eventually.mp hevent)
  have hpoint : ∀ n : ℕ, ε ≤ dist (a n / b n) 1 →
      1 + ε ≤ a n / b n ∨ a n / b n ≤ 1 - ε := by
    intro n hn
    rw [Real.dist_eq] at hn
    by_cases hr : 1 ≤ a n / b n
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hn
      linarith
    · right
      have hr' : a n / b n ≤ 1 := le_of_not_ge hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr')] at hn
      linarith
  have hcases := hfreq.mono hpoint
  rw [frequently_or_distrib] at hcases
  rcases hcases with hupper | hlower
  · let lam : ℝ := 1 + ε
    have hlam : 0 < lam := by dsimp [lam]; linarith
    have hlam1 : 1 < lam := by dsimp [lam]; linarith
    let mid : ℝ := (1 + lam⁻¹) / 2
    have hinv : lam⁻¹ < 1 := (inv_lt_one₀ hlam).mpr hlam1
    have hmid1 : mid < 1 := by dsimp [mid]; linarith
    have hmidinv : lam⁻¹ < mid := by dsimp [mid]; linarith
    have haBig := ha.eventually (lt_mem_nhds hmid1)
    have hsSmall := (hscaled hlam).eventually (gt_mem_nhds hmidinv)
    obtain ⟨n, hn, hna, hns, hnb⟩ :=
      (hupper.and_eventually (haBig.and (hsSmall.and hbPos))).exists
    have hle : lam * b n ≤ a n := (le_div_iff₀ hnb).mp (by simpa only [lam] using hn)
    have hprod : (n : ℝ) * offspringTail μ (a n) ≤
        (n : ℝ) * offspringTail μ (lam * b n) :=
      mul_le_mul_of_nonneg_left (antitone_offspringTail μ hle) (Nat.cast_nonneg n)
    linarith
  · let lam : ℝ := max (1 / 2) (1 - ε / 2)
    have hlam : 0 < lam := by
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
    have hlam1 : lam < 1 := max_lt (by norm_num) (by linarith)
    have hinv : 1 < lam⁻¹ := (one_lt_inv₀ hlam).mpr hlam1
    let mid : ℝ := (1 + lam⁻¹) / 2
    have hmid1 : 1 < mid := by dsimp [mid]; linarith
    have hmidinv : mid < lam⁻¹ := by dsimp [mid]; linarith
    have haSmall := ha.eventually (gt_mem_nhds hmid1)
    have hsBig := (hscaled hlam).eventually (lt_mem_nhds hmidinv)
    obtain ⟨n, hn, hna, hns, hnb⟩ :=
      (hlower.and_eventually (haSmall.and (hsBig.and hbPos))).exists
    have hn' : a n / b n ≤ lam := by
      apply hn.trans
      exact (show 1 - ε ≤ 1 - ε / 2 by linarith).trans (le_max_right _ _)
    have hle : a n ≤ lam * b n := (div_le_iff₀ hnb).mp hn'
    have hprod : (n : ℝ) * offspringTail μ (lam * b n) ≤
        (n : ℝ) * offspringTail μ (a n) :=
      mul_le_mul_of_nonneg_left (antitone_offspringTail μ hle) (Nat.cast_nonneg n)
    linarith

private theorem isOffspringQuantile_add_one {μ : PMF ℕ} {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) : IsOffspringQuantile μ (fun n => a n + 1) := by
  simpa only [IsOffspringQuantile, IsStepQuantile, stepTail_eq_offspringTail] using ha

private theorem div_self_add_one_tendsto_one {a : ℕ → ℝ} (haTop : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ => a n / (a n + 1)) atTop (𝓝 1) := by
  have hadd : Tendsto (fun n : ℕ => a n + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 haTop
  have hinv : Tendsto (fun n : ℕ => (a n + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hadd
  have hmain : Tendsto (fun n : ℕ => 1 - (a n + 1)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  apply hmain.congr'
  filter_upwards [hadd.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']
  ring

/-- A step quantile and an offspring quantile have the same asymptotic scale. -/
theorem quantile_ratio_tendsto_one {μ : PMF ℕ} {a a' : ℕ → ℝ} (hμ : IsLocalCauchy μ)
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') :
    Tendsto (fun n : ℕ => a n / a' n) atTop (𝓝 1) := by
  have haTop := ha.tendsto_atTop hμ
  have ha'Top := ha'.tendsto_atTop hμ
  have hbase := offspringQuantile_ratio_tendsto_one hμ (isOffspringQuantile_add_one ha) ha'
  have hmain := (div_self_add_one_tendsto_one haTop).mul hbase
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [haTop.eventually_gt_atTop 0, ha'Top.eventually_gt_atTop 0] with n hn hn'
  field_simp [(by linarith : a n ≠ 0), (by linarith : a n + 1 ≠ 0), hn'.ne']

/-- Any two step quantiles have the same asymptotic scale. -/
theorem stepQuantile_ratio_tendsto_one {μ : PMF ℕ} {a b : ℕ → ℝ}
    (hμ : IsLocalCauchy μ) (ha : IsStepQuantile μ a) (hb : IsStepQuantile μ b) :
    Tendsto (fun n : ℕ => a n / b n) atTop (𝓝 1) := by
  have haTop := ha.tendsto_atTop hμ
  have hbTop := hb.tendsto_atTop hμ
  have hbase := offspringQuantile_ratio_tendsto_one hμ
    (isOffspringQuantile_add_one ha) (isOffspringQuantile_add_one hb)
  have hbInv : Tendsto (fun n : ℕ => (b n + 1) / b n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      (div_self_add_one_tendsto_one hbTop).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hmain := (div_self_add_one_tendsto_one haTop).mul (hbase.mul hbInv)
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [haTop.eventually_gt_atTop 0, hbTop.eventually_gt_atTop 0] with n hn hn'
  field_simp [(by linarith : a n ≠ 0), (by linarith : a n + 1 ≠ 0),
    (by linarith : b n ≠ 0), (by linarith : b n + 1 ≠ 0)]

/-- Slow variation transfers to ratios of sequences whose relative scale tends to one. -/
theorem tailFirstMoment_ratio_of_ratio {μ : PMF ℕ} (hμ : IsLocalCauchy μ)
    {c d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (hcd : Tendsto (fun n => c n / d n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => tailFirstMoment μ (c n) / tailFirstMoment μ (d n)) atTop (𝓝 1) := by
  have hT := Probability.slowlyVarying_ratio_of_tendsto_factor
    (antitone_tailFirstMoment μ hμ.1).measurable (Eventually.of_forall hμ.tailFirstMoment_pos)
    (tailFirstMoment_slowlyVarying μ hμ) hd hcd zero_lt_one
  apply hT.congr'
  filter_upwards [hd.eventually_gt_atTop 0] with n hn
  rw [div_mul_cancel₀ _ hn.ne']

/-- Tail first moments evaluated along step and offspring quantiles are asymptotic. -/
theorem tailFirstMoment_quantile_ratio {μ : PMF ℕ} {a a' : ℕ → ℝ} (hμ : IsLocalCauchy μ)
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') :
    Tendsto (fun n : ℕ => tailFirstMoment μ (a n) / tailFirstMoment μ (a' n)) atTop (𝓝 1) :=
  tailFirstMoment_ratio_of_ratio hμ (ha'.tendsto_atTop hμ) (quantile_ratio_tendsto_one hμ ha ha')

end CriticalTrees.Cauchy

