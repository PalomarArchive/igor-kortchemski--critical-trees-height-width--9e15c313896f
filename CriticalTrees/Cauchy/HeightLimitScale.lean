module

public import CriticalTrees.Cauchy.ScaleKeyProofs
public import CriticalTrees.Cauchy.ScaleComparison
public import CriticalTrees.Cauchy.ResidualRegularity

/-! # Scale bookkeeping for the height limit

`h_n b_n / n → ∞` and `h_n → ∞`, the two facts needed for the hub-depth estimate
(blueprint (2) and the bound `d_n / h_n → 0`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem ellStar_antitone_of_one_le (μ : PMF ℕ) (hm : Law.IsCritical μ) {x y : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) : ellStar μ y ≤ ellStar μ x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
  unfold ellStar
  apply monotoneOn_ell μ hm
  · exact ⟨one_div_nonneg.mpr hypos.le, by simpa using one_div_le_one_div_of_le zero_lt_one (hx.trans hxy)⟩
  · exact ⟨one_div_nonneg.mpr hxpos.le, by simpa using one_div_le_one_div_of_le zero_lt_one hx⟩
  · exact one_div_le_one_div_of_le hxpos hxy

theorem heightScale_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a'' : ℕ → ℝ}
    (ha'' : IsStepQuantile μ a'') (ha : IsOffspringQuantile μ a) :
    Tendsto (heightScale μ a) atTop atTop := by
  have hbt := centering_tendsto_atTop μ hμ ha'' (ha''.tendsto_atTop hμ)
  have hV := (lem_equiv μ hμ ha'' ha).2.2.1
  have hS := (scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary).comp hbt
  have := hS.atTop_mul_pos zero_lt_one hV
  refine this.congr' ?_
  filter_upwards [hS.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_def] at hn ⊢
  field_simp

theorem heightScale_mul_centering_div_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a a'' : ℕ → ℝ} (ha'' : IsStepQuantile μ a'') (ha : IsOffspringQuantile μ a) :
    Tendsto (fun n : ℕ => heightScale μ a n * centering μ a'' n / (n : ℝ)) atTop atTop := by
  obtain ⟨hm, L, hmeas, hpos, hL, hmass⟩ := id hμ
  have hne := hμ.nonunary
  have hat := ha''.tendsto_atTop hμ
  have hbt := centering_tendsto_atTop μ hμ ha'' hat
  have hV := (lem_equiv μ hμ ha'' ha).2.2.1
  obtain ⟨-, -, -, -, h5, h6, -⟩ := rk_anbn μ hμ L hmeas hpos hL hmass ha''
  have hS := (scaleIntegral_tendsto_atTop μ hm hne).comp hbt
  have hE := (ellStar_mul_scaleIntegral_tendsto_atTop μ hμ).comp hbt
  have hla : ∀ᶠ n : ℕ in atTop, 1 ≤ a'' n := hat.eventually_ge_atTop 1
  have hab : ∀ᶠ n : ℕ in atTop, a'' n ≤ centering μ a'' n := by
    filter_upwards [h6.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      hbt.eventually_gt_atTop 0] with n h1 h2
    have := (div_lt_one h2).mp h1
    exact this.le
  have hP3 : Tendsto (fun n : ℕ => ellStar μ (a'' n) * scaleIntegral μ (centering μ a'' n))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hE
    filter_upwards [hla, hab, hS.eventually (eventually_gt_atTop 0)] with n h1 h2 h3
    simp only [Function.comp_def] at h3 ⊢
    exact mul_le_mul_of_nonneg_right (ellStar_antitone_of_one_le μ hm h1 h2) h3.le
  have h11 : Tendsto (fun n : ℕ => heightScale μ a n / scaleIntegral μ (centering μ a'' n) *
      (centering μ a'' n / ((n : ℝ) * ellStar μ (a'' n)))) atTop (𝓝 1) := by
    simpa using hV.mul h5
  have hprod := h11.pos_mul_atTop zero_lt_one hP3
  refine hprod.congr' ?_
  filter_upwards [hla, hS.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n h1 h3 h4
  simp only [Function.comp_def] at h3
  have hl := ellStar_pos μ hm hne h1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

end CriticalTrees.Cauchy
