module

public import CriticalTrees.Cauchy.InverseBounds
public import CriticalTrees.Cauchy.InverseRealLogLimit
public import CriticalTrees.Cauchy.LocalCauchy
public import CriticalTrees.Cauchy.ScaleLimits
public import CriticalTrees.Probability.RapidVariation
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Survival probabilities at the scaled height thresholds -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The integral scale is increasing on its positive domain. -/
theorem monotoneOn_scaleIntegral (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    MonotoneOn (scaleIntegral μ) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hxmem : 1 / x ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hxpos, by simpa using one_div_le_one_div_of_le zero_lt_one hx⟩
  have hymem : 1 / y ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hypos, by simpa using one_div_le_one_div_of_le zero_lt_one hy⟩
  have hxscale : scaleIntegral μ x = survivalScale μ (1 / x) := by
    rw [survivalScale_eq_scaleIntegral μ hm hne (1 / x) hxmem.1 hxmem.2]
    simp only [one_div, inv_inv]
  have hyscale : scaleIntegral μ y = survivalScale μ (1 / y) := by
    rw [survivalScale_eq_scaleIntegral μ hm hne (1 / y) hymem.1 hymem.2]
    simp only [one_div, inv_inv]
  rw [hxscale, hyscale]
  exact (strictAntiOn_survivalScale μ hm hne).antitoneOn hymem hxmem
    (one_div_le_one_div_of_le hxpos hxy)

/-- The reciprocal of the inverse survival scale is a left inverse of the
integral scale on nonnegative arguments. -/
theorem scaleIntegral_inv_inverseSurvivalScale (μ : PMF ℕ)
    (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) {y : ℝ} (hy : 0 ≤ y) :
    scaleIntegral μ (inverseSurvivalScale μ y)⁻¹ = y := by
  have hs := inverseSurvivalScale_mem μ y
  rw [← one_div, ← survivalScale_eq_scaleIntegral μ hm hne _ hs.1 hs.2]
  exact survivalScale_inverse μ hm hne hy

/-- Reciprocal form of the left-inverse identity at an argument at least one. -/
theorem inverseSurvivalScale_scaleIntegral (μ : PMF ℕ)
    (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    inverseSurvivalScale μ (scaleIntegral μ x) = x⁻¹ := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hmem : x⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hxpos, by simpa using inv_le_one_of_one_le₀ hx⟩
  rw [← inverse_survivalScale μ hm hne hmem,
    survivalScale_eq_scaleIntegral μ hm hne _ hmem.1 hmem.2]
  simp only [one_div, inv_inv]

/-- Rapid variation of the inverse survival scale. -/
theorem inverseSurvivalScale_rapid (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    (hV : StableTrees.SlowlyVarying (scaleIntegral μ)) :
    (∀ δ : ℝ, 0 < δ → Tendsto (fun y : ℝ =>
      inverseSurvivalScale μ ((1 + δ) * y) / inverseSurvivalScale μ y) atTop (𝓝 0)) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto (fun y : ℝ =>
      inverseSurvivalScale μ ((1 - δ) * y) / inverseSurvivalScale μ y) atTop atTop) := by
  let F : ℝ → ℝ := inverseSurvivalScale μ
  let G : ℝ → ℝ := fun y => (F y)⁻¹
  have hVG : ∀ y : ℝ, 0 ≤ y → scaleIntegral μ (G y) = y := by
    intro y hy
    exact scaleIntegral_inv_inverseSurvivalScale μ hm hne hy
  have hFwithin : Tendsto F atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨inverseSurvivalScale_tendsto_zero μ hm hne,
      Eventually.of_forall fun y => (inverseSurvivalScale_mem μ y).1⟩
  have hG : Tendsto G atTop atTop := tendsto_inv_nhdsGT_zero.comp hFwithin
  have hmono := monotoneOn_scaleIntegral μ hm hne
  constructor
  · intro δ hδ
    have htop := Probability.tendsto_inverse_ratio_atTop_of_one_lt hV hmono hVG hG
      (show 1 < 1 + δ by linarith)
    have hinv := tendsto_inv_atTop_zero.comp htop
    apply hinv.congr'
    filter_upwards [] with y
    simp only [Function.comp_def, G, F, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · intro δ hδ hδ1
    have hzero := Probability.tendsto_inverse_ratio_zero_of_lt_one hV hmono hVG hG
      (show 0 < 1 - δ by linarith) (show 1 - δ < 1 by linarith)
    have hwithin : Tendsto (fun y : ℝ => G ((1 - δ) * y) / G y) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hzero, Eventually.of_forall fun y => ?_⟩
      exact div_pos (inv_pos.mpr (inverseSurvivalScale_mem μ _).1)
        (inv_pos.mpr (inverseSurvivalScale_mem μ _).1)
    have htop := tendsto_inv_nhdsGT_zero.comp hwithin
    apply htop.congr'
    filter_upwards [] with y
    simp only [Function.comp_def, G, F, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

/-- Ceilings preserve the linear asymptotic along any positive real scale
tending to infinity. -/
theorem tendsto_nat_ceil_mul_div {a : ℝ} {h y : ℕ → ℝ}
    (hy : Tendsto y atTop atTop) (hh : Tendsto (fun n => h n / y n) atTop (𝓝 1))
    (ha : ∀ᶠ n : ℕ in atTop, 0 ≤ a * h n) :
    Tendsto (fun n => (Nat.ceil (a * h n) : ℝ) / y n) atTop (𝓝 a) := by
  have hypos : ∀ᶠ n : ℕ in atTop, 0 < y n := hy.eventually_ge_atTop 1 |>.mono
    fun n hn => zero_lt_one.trans_le hn
  have hinv : Tendsto (fun n => (y n)⁻¹) atTop (𝓝 0) := hy.inv_tendsto_atTop
  have hdiff : Tendsto
      (fun n => ((Nat.ceil (a * h n) : ℝ) - a * h n) / y n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa only [one_div] using hinv)
    · filter_upwards [hypos] with n hn
      exact div_nonneg (sub_nonneg.mpr (Nat.le_ceil _)) hn.le
    · filter_upwards [hypos, ha] with n hn han
      rw [← one_div]
      apply (div_le_div_of_nonneg_right _ hn.le)
      linarith [Nat.ceil_lt_add_one han]
  have hmain := (hh.const_mul a).add hdiff
  convert hmain using 1
  · funext n
    ring
  · simp


/-- Survival at heights just above and just below the integral scale. -/
theorem survival_height_threshold_limits (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (hV : StableTrees.SlowlyVarying (scaleIntegral μ)) {b h : ℕ → ℝ}
    (hb : Tendsto b atTop atTop)
    (hh : Tendsto (fun n : ℕ => h n / scaleIntegral μ (b n)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => b n * survival μ ⌈(1 + ε) * h n⌉₊) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => b n * survival μ ⌈(1 - ε) * h n⌉₊) atTop atTop := by
  let hm : Law.IsCritical μ := hμ.1
  let hne : μ 1 ≠ 1 := hμ.nonunary
  let y : ℕ → ℝ := fun n => scaleIntegral μ (b n)
  have hy : Tendsto y atTop atTop := (scaleIntegral_tendsto_atTop μ hm hne).comp hb
  change Tendsto (fun n : ℕ => h n / y n) atTop (𝓝 1) at hh
  have hb1 : ∀ᶠ n : ℕ in atTop, 1 ≤ b n := hb.eventually_ge_atTop 1
  have hy1 : ∀ᶠ n : ℕ in atTop, 1 ≤ y n := hy.eventually_ge_atTop 1
  have hFid : ∀ᶠ n : ℕ in atTop, inverseSurvivalScale μ (y n) = (b n)⁻¹ := by
    filter_upwards [hb1] with n hn
    exact inverseSurvivalScale_scaleIntegral μ hm hne hn
  have hhnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ h n := by
    filter_upwards [hh.eventually (eventually_gt_nhds zero_lt_one), hy1] with n hn hyn
    have hypos : 0 < y n := zero_lt_one.trans_le hyn
    exact ((div_pos_iff_of_pos_right hypos).mp hn).le
  have hrapid := inverseSurvivalScale_rapid μ hm hne hV
  constructor
  · have ha : ∀ᶠ n : ℕ in atTop, 0 ≤ (1 + ε) * h n := by
      filter_upwards [hhnonneg] with n hn
      exact mul_nonneg (by linarith) hn
    have hmdiv : Tendsto
        (fun n => (Nat.ceil ((1 + ε) * h n) : ℝ) / y n) atTop (𝓝 (1 + ε)) :=
      tendsto_nat_ceil_mul_div hy hh ha
    have hmupper : ∀ᶠ n : ℕ in atTop,
        (1 + ε / 2) * y n ≤ (Nat.ceil ((1 + ε) * h n) : ℝ) := by
      filter_upwards [hmdiv.eventually
        (eventually_gt_nhds (show 1 + ε / 2 < 1 + ε by linarith)), hy1] with n hn hyn
      exact ((lt_div_iff₀ (zero_lt_one.trans_le hyn)).mp hn).le
    have hzero : Tendsto (fun n =>
        inverseSurvivalScale μ ((1 + ε / 2) * y n) / inverseSurvivalScale μ (y n))
        atTop (𝓝 0) := (hrapid.1 (ε / 2) (by linarith)).comp hy
    apply squeeze_zero' _ _ hzero
    · filter_upwards [hb1] with n hn
      exact mul_nonneg (zero_le_one.trans hn) (survival_nonneg μ _)
    · filter_upwards [hb1, hFid, hmupper, hy1] with n hbn hFn hmn hyn
      have hb0 : 0 ≤ b n := zero_le_one.trans hbn
      have hFanti : inverseSurvivalScale μ (Nat.ceil ((1 + ε) * h n) : ℝ) ≤
          inverseSurvivalScale μ ((1 + ε / 2) * y n) :=
        (strictAntiOn_inverseSurvivalScale μ hm hne).antitoneOn
          (mul_nonneg (by linarith) (zero_le_one.trans hyn))
          (Nat.cast_nonneg _) hmn
      calc
        b n * survival μ ⌈(1 + ε) * h n⌉₊
            ≤ b n * inverseSurvivalScale μ (Nat.ceil ((1 + ε) * h n) : ℝ) :=
          mul_le_mul_of_nonneg_left (survival_le_inverse_nat μ hm hne _) hb0
        _ ≤ b n * inverseSurvivalScale μ ((1 + ε / 2) * y n) :=
          mul_le_mul_of_nonneg_left hFanti hb0
        _ = inverseSurvivalScale μ ((1 + ε / 2) * y n) / inverseSurvivalScale μ (y n) := by
          rw [hFn]
          simp only [div_eq_mul_inv, inv_inv, mul_comm]
  · by_cases hε1 : 1 ≤ ε
    · have hceil : ∀ᶠ n : ℕ in atTop, ⌈(1 - ε) * h n⌉₊ = 0 := by
        filter_upwards [hhnonneg] with n hn
        exact Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
      apply hb.congr'
      filter_upwards [hceil] with n hn
      simp only [hn, survival_zero, mul_one]
    · have ha : ∀ᶠ n : ℕ in atTop, 0 ≤ (1 - ε) * h n := by
        filter_upwards [hhnonneg] with n hn
        exact mul_nonneg (by linarith) hn
      have hmdiv : Tendsto
          (fun n => (Nat.ceil ((1 - ε) * h n) : ℝ) / y n) atTop (𝓝 (1 - ε)) :=
        tendsto_nat_ceil_mul_div hy hh ha
      have hmTop : Tendsto (fun n => Nat.ceil ((1 - ε) * h n)) atTop atTop := by
        apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
        exact hy.num (by linarith) hmdiv
      obtain ⟨C, hC, hbounds⟩ := inverse_survival_bounds μ hm hne
      have hlog : Tendsto (fun n =>
          Real.log (inverseSurvivalScale μ (Nat.ceil ((1 - ε) * h n) : ℝ)) /
            (Nat.ceil ((1 - ε) * h n) : ℝ)) atTop (𝓝 0) :=
        (inverse_log_div_tendsto_zero μ hm hne).comp hmTop
      have hshift : Tendsto (fun n =>
          ((Nat.ceil ((1 - ε) * h n) : ℝ) -
            C * Real.log (inverseSurvivalScale μ (Nat.ceil ((1 - ε) * h n) : ℝ))) / y n)
          atTop (𝓝 (1 - ε)) := by
        have hmain := hmdiv.sub ((hlog.mul hmdiv).const_mul C)
        have hmain' : Tendsto (fun n =>
            (Nat.ceil ((1 - ε) * h n) : ℝ) / y n -
              C * ((Real.log (inverseSurvivalScale μ (Nat.ceil ((1 - ε) * h n) : ℝ)) /
                (Nat.ceil ((1 - ε) * h n) : ℝ)) *
                  ((Nat.ceil ((1 - ε) * h n) : ℝ) / y n)))
            atTop (𝓝 (1 - ε)) := by
          simpa only [zero_mul, mul_zero, sub_zero] using hmain
        apply hmain'.congr'
        filter_upwards [hmTop.eventually_ge_atTop 1, hy1] with n hmn hyn
        have hmne : (Nat.ceil ((1 - ε) * h n) : ℝ) ≠ 0 := by
          exact_mod_cast (show Nat.ceil ((1 - ε) * h n) ≠ 0 by omega)
        have hyne : y n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hyn)
        field_simp
      have hshift_le : ∀ᶠ n : ℕ in atTop,
          (Nat.ceil ((1 - ε) * h n) : ℝ) -
            C * Real.log (inverseSurvivalScale μ (Nat.ceil ((1 - ε) * h n) : ℝ)) ≤
          (1 - ε / 4) * y n := by
        filter_upwards [hshift.eventually
          (eventually_lt_nhds (show 1 - ε < 1 - ε / 4 by linarith)), hy1] with n hn hyn
        exact ((div_lt_iff₀ (zero_lt_one.trans_le hyn)).mp hn).le
      have htop : Tendsto (fun n =>
          inverseSurvivalScale μ ((1 - ε / 4) * y n) / inverseSurvivalScale μ (y n))
          atTop atTop := (hrapid.2 (ε / 4) (by linarith) (by linarith)).comp hy
      apply tendsto_atTop_mono' atTop _ htop
      filter_upwards [hb1, hFid, hmTop.eventually_ge_atTop 1, hshift_le, hy1]
        with n hbn hFn hmn hshiftn hyn
      have hqmem : survival μ (Nat.ceil ((1 - ε) * h n)) ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨survival_pos μ hm _, survival_le_one μ _⟩
      have hscale0 : 0 ≤ survivalScale μ (survival μ (Nat.ceil ((1 - ε) * h n))) :=
        survivalScale_nonneg μ hm hne hqmem
      have hz0 : 0 ≤ (Nat.ceil ((1 - ε) * h n) : ℝ) -
          C * Real.log (inverseSurvivalScale μ (Nat.ceil ((1 - ε) * h n) : ℝ)) :=
        hscale0.trans (hbounds _ hmn).2.le
      have hQ : inverseSurvivalScale μ
          ((Nat.ceil ((1 - ε) * h n) : ℝ) -
            C * Real.log (inverseSurvivalScale μ (Nat.ceil ((1 - ε) * h n) : ℝ))) <
          survival μ (Nat.ceil ((1 - ε) * h n)) := by
        have hlt := (strictAntiOn_inverseSurvivalScale μ hm hne) hscale0 hz0 (hbounds _ hmn).2
        rwa [inverse_survivalScale μ hm hne hqmem] at hlt
      have hFd : inverseSurvivalScale μ ((1 - ε / 4) * y n) ≤
          inverseSurvivalScale μ ((Nat.ceil ((1 - ε) * h n) : ℝ) -
            C * Real.log (inverseSurvivalScale μ (Nat.ceil ((1 - ε) * h n) : ℝ))) :=
        (strictAntiOn_inverseSurvivalScale μ hm hne).antitoneOn hz0
          (mul_nonneg (by linarith) (zero_le_one.trans hyn)) hshiftn
      calc
        inverseSurvivalScale μ ((1 - ε / 4) * y n) / inverseSurvivalScale μ (y n)
            = b n * inverseSurvivalScale μ ((1 - ε / 4) * y n) := by
          rw [hFn]
          simp only [div_eq_mul_inv, inv_inv, mul_comm]
        _ ≤ b n * survival μ ⌈(1 - ε) * h n⌉₊ :=
          mul_le_mul_of_nonneg_left (hFd.trans_lt hQ).le (zero_le_one.trans hbn)

end CriticalTrees.Cauchy
