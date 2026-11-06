module

public import CriticalTrees.Law.ProgenyGF
public import CriticalTrees.Cauchy.SurvivalDefinitions
public import CriticalTrees.Cauchy.ScaleBridges
public import CriticalTrees.Cauchy.SurvivalRecurrence
public import CriticalTrees.Cauchy.ResidualRegularity
public import CriticalTrees.Cauchy.ResidualSeries
public import CriticalTrees.Cauchy.LocalCauchy
public import CriticalTrees.Cauchy.Quantile
public import CriticalTrees.Cauchy.Centering
public import CriticalTrees.Cauchy.TailMeanComparison
public import CriticalTrees.Cauchy.TailMeanBasics
public import CriticalTrees.Cauchy.AbelianTailMean
public import CriticalTrees.Cauchy.ScaleRegularity
public import CriticalTrees.Cauchy.WeakRecords

/-! # Total-progeny generating function and tail bound (blueprint Lemmas 12–13) -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace CriticalTrees.Cauchy

noncomputable section

private theorem progenyGF_le_one (μ : PMF ℕ) {s : ℝ≥0∞} (hs : s ≤ 1) :
    Law.progenyGF μ s ≤ 1 := by
  refine le_trans ?_ (Law.tsum_sizeMass_le_one μ)
  rw [Law.progenyGF_eq_tsum_sizeMass]
  refine ENNReal.tsum_le_tsum fun k => ?_
  calc Law.sizeMass μ k * s ^ k ≤ Law.sizeMass μ k * 1 := by gcongr; exact pow_le_one₀ bot_le hs
    _ = _ := mul_one _

private theorem tsum_toReal_progeny (μ : PMF ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    (∑' k : ℕ, (Law.sizeMass μ k).toReal * s ^ k) =
      (Law.progenyGF μ (ENNReal.ofReal s)).toReal := by
  rw [Law.progenyGF_eq_tsum_sizeMass, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun k => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs0]
  · intro k
    refine ENNReal.mul_ne_top (Law.sizeMass_ne_top μ k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem progeny_pgf_eq (μ : PMF ℕ) (hm : Law.IsCritical μ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (∑' k : ℕ, (Law.sizeMass μ k).toReal * s ^ k) =
      s * pgf μ (∑' k : ℕ, (Law.sizeMass μ k).toReal * s ^ k) := by
  have _ := hm
  rw [tsum_toReal_progeny μ hs0]
  set E := Law.progenyGF μ (ENNReal.ofReal s) with hE
  have hEne : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (progenyGF_le_one μ (by simpa using hs1.le))
  have h := Law.progenyGF_eq μ (ENNReal.ofReal s)
  rw [← hE] at h
  have hG : offspringGF μ.toMeasure E = ∑' k : ℕ, μ k * E ^ k := by
    simp [offspringGF, PMF.toMeasure_apply_singleton]
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0, ← hG] at h2
  rw [pgf, ENNReal.ofReal_toReal hEne]
  exact h2

/-- The size-generating function, in real coordinates. -/
private def Fr (μ : PMF ℕ) (s : ℝ) : ℝ := ∑' k : ℕ, (Law.sizeMass μ k).toReal * s ^ k

private theorem Fr_nonneg (μ : PMF ℕ) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Fr μ s :=
  tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs k)

private theorem Fr_le_one (μ : PMF ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Fr μ s ≤ 1 := by
  unfold Fr
  rw [tsum_toReal_progeny μ hs0]
  have := progenyGF_le_one μ (s := ENNReal.ofReal s) (by simpa using hs1)
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top this

/-- Key identity and bounds at `q = 1 - F(s)`. -/
private theorem residual_bound (μ : PMF ℕ) (hm : Law.IsCritical μ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    0 < 1 - Fr μ s ∧ 1 - Fr μ s ≤ 1 ∧
      (1 - Fr μ s) * ell μ (1 - Fr μ s) ≤ (1 - s) / s := by
  have hF := progeny_pgf_eq μ hm hs0.le hs1
  change Fr μ s = s * pgf μ (Fr μ s) at hF
  have hF0 := Fr_nonneg μ s hs0.le
  have hF1 := Fr_le_one μ hs0.le hs1.le
  have hFs : Fr μ s ≤ s := by
    rw [hF]
    calc s * pgf μ (Fr μ s) ≤ s * 1 := by gcongr; exact pgf_le_one μ hF1
      _ = s := mul_one s
  have hq : 0 < 1 - Fr μ s := by linarith
  refine ⟨hq, by linarith, ?_⟩
  have hpg : pgf μ (Fr μ s) = Fr μ s / s := by field_simp; linarith
  have : (1 - Fr μ s) * ell μ (1 - Fr μ s) = Fr μ s / s - Fr μ s := by
    rw [ell, mul_div_cancel₀ _ hq.ne', sub_sub_cancel, hpg]
  rw [this]
  have : (1 - s) / s = 1 / s - 1 := by field_simp
  rw [this]
  have h3 : 0 ≤ 1 / s - 1 := by
    rw [sub_nonneg, le_div_iff₀ hs0]; linarith
  rw [div_eq_mul_one_div (Fr μ s) s]
  nlinarith [mul_nonneg (sub_nonneg.2 hF1) h3]

private theorem hasSum_sizeMass (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    HasSum (fun k : ℕ => (Law.sizeMass μ k).toReal) 1 := by
  have h := Law.tsum_sizeMass_eq_one hm hne
  have hs : Summable fun k : ℕ => (Law.sizeMass μ k).toReal :=
    ENNReal.summable_toReal (h ▸ ENNReal.one_ne_top)
  have := ENNReal.tsum_toReal_eq (f := fun k => Law.sizeMass μ k) (Law.sizeMass_ne_top μ)
  rw [h, ENNReal.toReal_one] at this
  have h3 := hs.hasSum
  rwa [← this] at h3

private theorem summable_Fr (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable fun k : ℕ => (Law.sizeMass μ k).toReal * s ^ k :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0 k))
    (fun k => by
      calc (Law.sizeMass μ k).toReal * s ^ k ≤ (Law.sizeMass μ k).toReal * 1 := by
            gcongr; exact pow_le_one₀ hs0 hs1
        _ = _ := mul_one _)
    (hasSum_sizeMass μ hm hne).summable

/-- The tail of the size distribution as a sum of the atoms beyond `j`. -/
private theorem tail_eq_tsum (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (j : ℕ) :
    1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal =
      ∑' k : ℕ, if j < k then (Law.sizeMass μ k).toReal else 0 := by
  have hs := (hasSum_sizeMass μ hm hne).summable
  have hsplit : ∀ k : ℕ, (Law.sizeMass μ k).toReal =
      (if k ≤ j then (Law.sizeMass μ k).toReal else 0) +
        (if j < k then (Law.sizeMass μ k).toReal else 0) := by
    intro k
    by_cases h : k ≤ j
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  have h1 : Summable fun k : ℕ => if k ≤ j then (Law.sizeMass μ k).toReal else 0 :=
    hs.of_nonneg_of_le (fun k => by split_ifs <;> simp)
      (fun k => by split_ifs <;> simp)
  have h2 : Summable fun k : ℕ => if j < k then (Law.sizeMass μ k).toReal else 0 :=
    hs.of_nonneg_of_le (fun k => by split_ifs <;> simp)
      (fun k => by split_ifs <;> simp)
  have htot := (hasSum_sizeMass μ hm hne).tsum_eq
  have hfin : ∑' k : ℕ, (if k ≤ j then (Law.sizeMass μ k).toReal else 0) =
      ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal := by
    rw [tsum_eq_sum (s := Finset.range (j + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp [Finset.mem_range.1 hk |> Nat.lt_succ_iff.1]
    · intro k hk
      have : ¬ k ≤ j := fun h => hk (Finset.mem_range.2 (by omega))
      simp [this]
  rw [← hfin, ← htot]
  conv_lhs => rw [show (∑' k : ℕ, (Law.sizeMass μ k).toReal) = ∑' k : ℕ,
    ((if k ≤ j then (Law.sizeMass μ k).toReal else 0) +
      (if j < k then (Law.sizeMass μ k).toReal else 0)) from tsum_congr hsplit]
  rw [h1.tsum_add h2]
  ring

private theorem tail_nonneg (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (j : ℕ) :
    0 ≤ 1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal := by
  rw [tail_eq_tsum μ hm hne]
  exact tsum_nonneg fun k => by split_ifs <;> simp

private theorem tail_sum_le (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, s ^ j * (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal) ≤
      (1 - Fr μ s) / (1 - s) := by
  have hs := (hasSum_sizeMass μ hm hne).summable
  have hterm : ∀ j : ℕ, Summable fun k : ℕ =>
      s ^ j * (if j < k then (Law.sizeMass μ k).toReal else 0) := fun j =>
    (hs.of_nonneg_of_le (fun k => by split_ifs <;> simp) (fun k => by split_ifs <;> simp)).mul_left _
  simp_rw [tail_eq_tsum μ hm hne, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun j _ => hterm j)]
  have hgeo : ∀ k : ℕ, ∑ j ∈ Finset.range k, s ^ j = (1 - s ^ k) / (1 - s) := by
    intro k
    rw [geom_sum_eq hs1.ne]
    have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1.ne
    have h2 : 1 - s ≠ 0 := sub_ne_zero.2 hs1.ne'
    field_simp
    ring
  have hsumR : Summable fun k : ℕ => (Law.sizeMass μ k).toReal * ((1 - s ^ k) / (1 - s)) := by
    have := (hs.sub (summable_Fr μ hm hne hs0.le hs1.le)).div_const (1 - s)
    refine this.congr fun k => ?_
    ring
  have hRHS : ∑' k : ℕ, (Law.sizeMass μ k).toReal * ((1 - s ^ k) / (1 - s)) =
      (1 - Fr μ s) / (1 - s) := by
    have : ∀ k : ℕ, (Law.sizeMass μ k).toReal * ((1 - s ^ k) / (1 - s)) =
        ((Law.sizeMass μ k).toReal - (Law.sizeMass μ k).toReal * s ^ k) / (1 - s) := by
      intro k; ring
    simp_rw [this]
    rw [tsum_div_const, (hs.hasSum.sub (summable_Fr μ hm hne hs0.le hs1.le).hasSum).tsum_eq,
      (hasSum_sizeMass μ hm hne).tsum_eq]
    rfl
  rw [← hRHS]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_sum fun j _ => hterm j) hsumR
  set p := (Law.sizeMass μ k).toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  calc ∑ i ∈ Finset.range N, s ^ i * (if i < k then p else 0)
      = ∑ i ∈ Finset.range N, if i < k then p * s ^ i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [mul_comm]
    _ = ∑ i ∈ (Finset.range N).filter (· < k), p * s ^ i := (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ Finset.range k, p * s ^ i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
        intro i hi
        simpa using (Finset.mem_filter.1 hi).2
    _ = p * ((1 - s ^ k) / (1 - s)) := by rw [← hgeo k, Finset.mul_sum]

private theorem eventually_psi_lower (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ centering μ a n ∧
      3 ≤ 4 * (n : ℝ) * ellStar μ (centering μ a n / 4) / centering μ a n := by
  have hμ' := hμ
  obtain ⟨hm, L, hmeas, hpos, hL, hmass⟩ := hμ'
  have hat : Tendsto a atTop atTop := ha.tendsto_atTop hμ
  have hTpos := hμ.tailFirstMoment_pos
  set T := tailFirstMoment μ with hT
  set b := centering μ a with hb
  have hρ := ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass
  have hr := (witness_div_tailFirstMoment_tendsto_zero μ hm L hmeas hpos hL hmass).comp hat
  have hcw := centering_div_widthScale_tendsto_one μ hμ ha hat
  -- κ = (b/W) ρ → 1
  have hκ := hcw.mul hρ
  rw [mul_one] at hκ
  have hκ' : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ b n / widthScale μ a n * ((n : ℝ) * L (a n) / a n) ∧
      b n / widthScale μ a n * ((n : ℝ) * L (a n) / a n) ≤ 2 := by
    filter_upwards [hκ.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2))] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  have hLa : ∀ᶠ n : ℕ in atTop, 0 < L (a n) := hat.eventually hpos
  have hapos : ∀ᶠ n : ℕ in atTop, 0 < a n := hat.eventually_gt_atTop 0
  have hrsmall : ∀ᶠ n : ℕ in atTop, L (a n) / T (a n) < 1 / 8 :=
    hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  -- M = a T / L
  have hbM : ∀ᶠ n : ℕ in atTop, b n ≤ 2 * (a n * T (a n) / L (a n)) ∧
      4 * a n ≤ b n ∧ (1 / 2 : ℝ) * (a n * T (a n) / L (a n)) ≤ b n := by
    filter_upwards [hκ', hLa, hapos, hrsmall, eventually_gt_atTop 0] with n hκn hLn han hrn hn0
    have hTn := hTpos (a n)
    have hW : widthScale μ a n = (n : ℝ) * T (a n) := rfl
    have hWpos : 0 < widthScale μ a n := by rw [hW]; positivity
    have hMdef : b n = (b n / widthScale μ a n * ((n : ℝ) * L (a n) / a n)) *
        (a n * T (a n) / L (a n)) := by
      rw [hW]
      field_simp
    have hMpos : 0 < a n * T (a n) / L (a n) := by positivity
    have hM8 : 8 * a n ≤ a n * T (a n) / L (a n) := by
      rw [div_lt_iff₀ hTn] at hrn
      rw [le_div_iff₀ hLn]
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hMdef]; nlinarith [hκn.2]
    · rw [hMdef]; nlinarith [hκn.1]
    · rw [hMdef]; nlinarith [hκn.1]
  have hbat : Tendsto b atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hat
    filter_upwards [hbM, hapos] with n h1 h2
    linarith [h1.2.1]
  have hfar : Tendsto (fun n : ℕ => T (b n) / T (a n)) atTop (𝓝 1) := by
    refine tailFirstMoment_ratio_far μ hμ L hmeas hpos hL hmass (K := 2) hat ?_ ?_
    · filter_upwards [hbM, hapos] with n h1 h2
      linarith [h1.2.1]
    · filter_upwards [hbM] with n h1
      exact h1.1
  have hb4 : Tendsto (fun n : ℕ => b n / 4) atTop atTop :=
    hbat.atTop_div_const (by norm_num)
  have hell := (ellStar_div_tailFirstMoment_tendsto_one μ hμ).comp hb4
  have hWb : Tendsto (fun n : ℕ => widthScale μ a n / b n) atTop (𝓝 1) := by
    have := hcw.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr' ?_
    filter_upwards with n
    exact inv_div _ _
  have hv := (hell.mul hfar).mul hWb
  rw [mul_one, mul_one] at hv
  filter_upwards [hv.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
    hbat.eventually_ge_atTop 4, hapos, eventually_gt_atTop 0, hbM] with n hvn hb4n han hn0 hbMn
  refine ⟨hb4n, ?_⟩
  have hbpos : 0 < b n := by linarith
  have hTa := hTpos (a n)
  have hTb := hTpos (b n)
  have hTb4 := hTpos (b n / 4)
  have hmono : T (b n) ≤ T (b n / 4) :=
    antitone_tailFirstMoment μ hm (by linarith)
  have hW : widthScale μ a n = (n : ℝ) * T (a n) := rfl
  have hkey : ellStar μ (b n / 4) / T (b n / 4) * (T (b n) / T (a n)) *
      (widthScale μ a n / b n) * (T (b n / 4) / T (b n)) =
      (n : ℝ) * ellStar μ (b n / 4) / b n := by
    rw [hW]
    field_simp
  have hratio : 1 ≤ T (b n / 4) / T (b n) := (one_le_div hTb).2 hmono
  have hvn' : 3 / 4 < ellStar μ (b n / 4) / T (b n / 4) * (T (b n) / T (a n)) *
      (widthScale μ a n / b n) := hvn
  have hge : 3 / 4 ≤ (n : ℝ) * ellStar μ (b n / 4) / b n := by
    rw [← hkey]
    have h0 : 0 ≤ ellStar μ (b n / 4) / T (b n / 4) * (T (b n) / T (a n)) *
      (widthScale μ a n / b n) := by linarith
    have := mul_le_mul_of_nonneg_left hratio h0
    linarith
  have : 4 * (n : ℝ) * ellStar μ (b n / 4) / b n = 4 * ((n : ℝ) * ellStar μ (b n / 4) / b n) := by
    ring
  rw [this]
  linarith

theorem sum_progeny_tail_le (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range n, (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal))
        ≤ 8 * Real.exp 1 * (n : ℝ) / centering μ a n := by
  have hm := hμ.1
  have hne := hμ.nonunary
  filter_upwards [eventually_psi_lower μ hμ ha, eventually_ge_atTop 2] with n hn hn2
  obtain ⟨hb4, hpsi⟩ := hn
  set b := centering μ a n with hbdef
  have hbpos : 0 < b := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set x : ℝ := 1 / n with hx
  have hx0 : 0 < x := by positivity
  have hxhalf : x ≤ 1 / 2 := by
    rw [hx, div_le_div_iff₀ hnpos (by norm_num)]; linarith
  set s := Real.exp (-x) with hsdef
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith)
    rwa [Real.exp_zero] at this
  obtain ⟨hq0, hq1, hqψ⟩ := residual_bound μ hm hs0 hs1
  set q := 1 - Fr μ s with hqdef
  have hexp : Real.exp x * s = 1 := by
    rw [hsdef, ← Real.exp_add]; simp
  have hE1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hE2 : 1 - x ≤ s := by linarith [Real.add_one_le_exp (-x)]
  -- (1-s)/s ≤ 2/n
  have hbound1 : (1 - s) / s ≤ 2 / n := by
    have : (1 - s) / s = Real.exp x - 1 := by
      field_simp
      nlinarith [hexp]
    rw [this]
    have h2 : Real.exp x ≤ 2 := by nlinarith [hexp, Real.exp_pos x]
    have : 2 / (n : ℝ) = 2 * x := by rw [hx]; ring
    rw [this]
    nlinarith [hexp, Real.exp_pos x]
  -- 1/(2n) ≤ 1 - s
  have hbound2 : x / 2 ≤ 1 - s := by
    have h3 : s * (1 + x) ≤ 1 := by nlinarith [hexp, Real.exp_pos x]
    nlinarith
  -- q < 4 / b
  have hell4 : ellStar μ (b / 4) = ell μ (4 / b) := by
    rw [← ellStar_reciprocal, one_div_div]
  have hqlt : q < 4 / b := by
    by_contra h
    push Not at h
    have hx4 : 0 < 4 / b := by positivity
    have hx41 : 4 / b ≤ 1 := by rw [div_le_one hbpos]; exact hb4
    have hmono := monotoneOn_ell μ hm ⟨hx4.le, hx41⟩ ⟨hq0.le, hq1⟩ h
    have h0 := ell_nonneg μ hm hx4.le hx41
    have hψ : (4 / b) * ell μ (4 / b) ≤ q * ell μ q :=
      mul_le_mul h hmono h0 hq0.le
    rw [hell4] at hpsi
    have h3 : 3 / (n : ℝ) ≤ (4 / b) * ell μ (4 / b) := by
      rw [div_le_iff₀ hnpos]
      have : (4 / b) * ell μ (4 / b) * n = 4 * (n : ℝ) * ell μ (4 / b) / b := by
        field_simp
      rw [this]
      exact hpsi
    have h4 : 3 / (n : ℝ) ≤ 2 / n := h3.trans (hψ.trans (hqψ.trans hbound1))
    rw [div_le_div_iff_of_pos_right hnpos] at h4
    linarith
  -- assemble
  have hsum := tail_sum_le μ hm hne hs0 hs1 n
  have hEs : ∀ j ∈ Finset.range n, 1 ≤ Real.exp 1 * s ^ j := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hj).le
    have : s ^ j = Real.exp (-(j * x)) := by
      rw [hsdef, ← Real.exp_nat_mul]; congr 1; ring
    rw [this, ← Real.exp_add]
    apply Real.one_le_exp
    have : (j : ℝ) * x ≤ 1 := by
      rw [hx, mul_one_div, div_le_one hnpos]; exact hj'
    linarith
  have hlow : (∑ j ∈ Finset.range n, (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal)) ≤
      Real.exp 1 * ∑ j ∈ Finset.range n,
        s ^ j * (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := tail_nonneg μ hm hne j
    have h1 := hEs j hj
    nlinarith
  have hqs : q / (1 - s) ≤ (4 / b) * (2 * n) := by
    have h1s : 0 < 1 - s := by linarith
    rw [div_le_iff₀ h1s]
    have : (4 / b) * (2 * n) * (1 - s) ≥ (4 / b) * (2 * n) * (x / 2) := by
      gcongr
    have h5 : (4 / b) * (2 * n) * (x / 2) = 4 / b := by
      rw [hx]; field_simp
    linarith
  calc _ ≤ _ := hlow
    _ ≤ Real.exp 1 * (q / (1 - s)) := by
        gcongr
    _ ≤ Real.exp 1 * ((4 / b) * (2 * n)) := by gcongr
    _ = 8 * Real.exp 1 * (n : ℝ) / b := by field_simp; ring

theorem expected_weak_records (μ : PMF ℕ) (hm : Law.IsCritical μ) (m : ℕ) :
    (∫ ω, (((Finset.Icc 1 m).filter (fun j =>
        ∀ i ≤ j, (∑ l : Fin m, if (l : ℕ) < i then ((ω l : ℤ) - 1) else 0) ≤
                 (∑ l : Fin m, if (l : ℕ) < j then ((ω l : ℤ) - 1) else 0))).card : ℝ)
      ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) =
    ∑ j ∈ Finset.Icc 1 m, (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal) := by
  have _ := hm
  have hcard : ∀ ω : Fin m → ℕ, (((Finset.Icc 1 m).filter (fun j =>
        ∀ i ≤ j, (∑ l : Fin m, if (l : ℕ) < i then ((ω l : ℤ) - 1) else 0) ≤
                 (∑ l : Fin m, if (l : ℕ) < j then ((ω l : ℤ) - 1) else 0))).card : ℝ) =
      ∑ j ∈ Finset.Icc 1 m,
        Set.indicator {ω : Fin m → ℕ | ∀ i ≤ j, stepSum m i ω ≤ stepSum m j ω} 1 ω := by
    intro ω
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : ∀ i ≤ j, (∑ l : Fin m, if (l : ℕ) < i then ((ω l : ℤ) - 1) else 0) ≤
                 (∑ l : Fin m, if (l : ℕ) < j then ((ω l : ℤ) - 1) else 0)
    · have h' : ω ∈ {ω : Fin m → ℕ | ∀ i ≤ j, stepSum m i ω ≤ stepSum m j ω} := h
      rw [ite_eq_left h, Set.indicator_of_mem h']; rfl
    · have h' : ω ∉ {ω : Fin m → ℕ | ∀ i ≤ j, stepSum m i ω ≤ stepSum m j ω} := h
      rw [ite_eq_right h, Set.indicator_of_notMem h']
  have hmeas : ∀ j : ℕ, MeasurableSet {ω : Fin m → ℕ | ∀ i ≤ j, stepSum m i ω ≤ stepSum m j ω} :=
    fun j => (Set.to_countable _).measurableSet
  simp_rw [hcard]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_indicator_one (hmeas j)]
    exact integral_weak_record μ (Finset.mem_Icc.1 hj).2
  · intro j _
    exact (integrable_const (1 : ℝ)).indicator (hmeas j)

end
end CriticalTrees.Cauchy
