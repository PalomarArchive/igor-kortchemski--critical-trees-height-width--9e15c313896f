module

public import CriticalTrees.Cauchy.HeightThreshold
public import CriticalTrees.Cauchy.Quantile
public import CriticalTrees.Cauchy.ScaleComparison
public import CriticalTrees.Cauchy.TailMeanComparison
public import CriticalTrees.Cauchy.Centering
import Mathlib.Tactic

/-! # Proofs of the frozen Cauchy scaling statements -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

private theorem slowlyVarying_ratio_of_monotoneOn {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 1)) (hpos : ∀ᶠ x : ℝ in atTop, 0 < f x)
    (hL : StableTrees.SlowlyVarying f) {c d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) (hcd : Tendsto (fun n => c n / d n) atTop (𝓝 1)) :
    Tendsto (fun n => f (c n) / f (d n)) atTop (𝓝 1) := by
  have hlow := (hL (1 / 2 : ℝ) (by norm_num)).comp hd
  have hupp := (hL (2 : ℝ) (by norm_num)).comp hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [hd.eventually_ge_atTop 2, hd.eventually hpos,
      hcd.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2))] with n hdn hfn hcd_n
    have hdpos : 0 < d n := by linarith
    have hcdlow : (1 / 2 : ℝ) * d n ≤ c n :=
      ((le_div_iff₀ hdpos).mp hcd_n.1.le)
    have hnlow : (1 : ℝ) ≤ (1 / 2 : ℝ) * d n := by linarith
    exact (div_le_div_of_nonneg_right
      (hf hnlow (hnlow.trans hcdlow) hcdlow) hfn.le)
  · filter_upwards [hd.eventually_ge_atTop 2, hd.eventually hpos,
      hcd.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2))] with n hdn hfn hcd_n
    have hdpos : 0 < d n := by linarith
    have hcupp : c n ≤ 2 * d n := by
      have := (div_lt_iff₀ hdpos).mp hcd_n.2
      linarith
    have hclow : (1 : ℝ) ≤ c n := by
      have := (le_div_iff₀ hdpos).mp hcd_n.1.le
      linarith
    exact div_le_div_of_nonneg_right
      (hf hclow (by linarith : (1 : ℝ) ≤ 2 * d n) hcupp) hfn.le

private theorem widthScale_offspring_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsOffspringQuantile μ a) : Tendsto (widthScale μ a) atTop atTop := by
  have haTop := ha.tendsto_atTop hμ
  have hprod : Tendsto (fun n : ℕ => a n * ((n : ℝ) * offspringTail μ (a n)))
      atTop atTop := haTop.atTop_mul_pos zero_lt_one ha
  apply tendsto_atTop_mono' atTop ?_ hprod
  filter_upwards [] with n
  change a n * ((n : ℝ) * offspringTail μ (a n)) ≤
    (n : ℝ) * tailFirstMoment μ (a n)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [tailFirstMoment_ge_mul_offspringTail μ hμ.1 (a n)]

private theorem heightScale_ratio_of_centering (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a q : ℕ → ℝ} (hda : Tendsto (centering μ a) atTop atTop)
    (hw : Tendsto (widthScale μ q) atTop atTop)
    (hcw : Tendsto (fun n => centering μ a n / widthScale μ q n) atTop (𝓝 1)) :
    Tendsto (fun n => heightScale μ q n / scaleIntegral μ (centering μ a n))
      atTop (𝓝 1) := by
  have hWV := ((scaleIntegral_div_tailScaleIntegral_tendsto_one μ hμ).inv₀
    (one_ne_zero : (1 : ℝ) ≠ 0)).comp hw
  have hVpos : ∀ᶠ x : ℝ in atTop, 0 < scaleIntegral μ x :=
    (scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary).eventually_gt_atTop 0
  have hmono : MonotoneOn (scaleIntegral μ) (Set.Ici 1) :=
    (strictMonoOn_scaleIntegral μ hμ.1 hμ.nonunary).monotoneOn
  have hVratio : Tendsto (fun n =>
      scaleIntegral μ (widthScale μ q n) / scaleIntegral μ (centering μ a n))
      atTop (𝓝 1) := by
    apply slowlyVarying_ratio_of_monotoneOn hmono hVpos
      (scaleIntegral_slowlyVarying μ hμ) hda
    simpa only [inv_div, inv_one] using hcw.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hmain : Tendsto (fun n =>
      (tailScaleIntegral μ (widthScale μ q n) / scaleIntegral μ (widthScale μ q n)) *
        (scaleIntegral μ (widthScale μ q n) / scaleIntegral μ (centering μ a n)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_div, inv_one, one_mul] using hWV.mul hVratio
  apply hmain.congr'
  filter_upwards [hw.eventually hVpos, hda.eventually hVpos] with n hVw hVd
  unfold heightScale
  field_simp [hVw.ne', hVd.ne']

private theorem affine_log_div_log (K δ : ℝ) :
    Tendsto (fun x : ℝ => (K + δ * Real.log x) / Real.log x) atTop (𝓝 δ) := by
  have hloginv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hK : Tendsto (fun x : ℝ => K / Real.log x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hloginv.const_mul K
  have hmain := hK.add_const δ
  simp only [zero_add] at hmain
  apply hmain.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
  field_simp [hx.ne']

private theorem slowlyVarying_log_div_log {L : ℝ → ℝ} (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L) :
    Tendsto (fun x : ℝ => Real.log (L x) / Real.log x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, B, hC, hB, hup⟩ := Probability.exists_slowlyVarying_potter_upper
    hmeas hpos hL hδ
  obtain ⟨D, E, hD, hE, hlow⟩ := Probability.exists_slowlyVarying_potter_reverse
    hmeas hpos hL hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  let A : ℝ := max 1 (max B (max E N))
  have hA : 1 ≤ A := le_max_left _ _
  have hBA : B ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hEA : E ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNA : N ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hLA : 0 < L A := hN A hNA
  let K : ℝ := Real.log (L A) + Real.log C - δ * Real.log A
  let J : ℝ := Real.log (L A) - Real.log D + δ * Real.log A
  have hupp : ∀ᶠ x : ℝ in atTop, Real.log (L x) ≤ K + δ * Real.log x := by
    filter_upwards [eventually_ge_atTop A] with x hx
    have hxpos : 0 < x := hApos.trans_le hx
    have hLx : 0 < L x := hN x (hNA.trans hx)
    have hb := hup A x hBA hx
    have hratio : 0 < L x / L A := div_pos hLx hLA
    have hl := Real.log_le_log hratio hb
    rw [Real.log_div hLx.ne' hLA.ne', Real.log_mul hC.ne'
      (Real.rpow_pos_of_pos (div_pos hxpos hApos) δ).ne',
      Real.log_rpow (div_pos hxpos hApos), Real.log_div hxpos.ne' hApos.ne'] at hl
    dsimp only [K]
    linarith
  have hdown : ∀ᶠ x : ℝ in atTop, J - δ * Real.log x ≤ Real.log (L x) := by
    filter_upwards [eventually_ge_atTop A] with x hx
    have hxpos : 0 < x := hApos.trans_le hx
    have hLx : 0 < L x := hN x (hNA.trans hx)
    have hb := hlow A x hEA hx
    have hratio : 0 < L A / L x := div_pos hLA hLx
    have hl := Real.log_le_log hratio hb
    rw [Real.log_div hLA.ne' hLx.ne', Real.log_mul hD.ne'
      (Real.rpow_pos_of_pos (div_pos hxpos hApos) δ).ne',
      Real.log_rpow (div_pos hxpos hApos), Real.log_div hxpos.ne' hApos.ne'] at hl
    dsimp only [J]
    linarith
  have huLim : Tendsto (fun x : ℝ => (K + δ * Real.log x) / Real.log x) atTop (𝓝 δ) :=
    affine_log_div_log K δ
  have hlLim : Tendsto (fun x : ℝ => (J + (-δ) * Real.log x) / Real.log x) atTop (𝓝 (-δ)) := by
    simpa only [neg_mul] using affine_log_div_log J (-δ)
  filter_upwards [hupp, hdown, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    huLim.eventually (Iio_mem_nhds (show δ < ε by dsimp [δ]; linarith)),
    hlLim.eventually (Ioi_mem_nhds (show -ε < -δ by dsimp [δ]; linarith))] with x hxup hxdown hlog hu hl
  have hub : Real.log (L x) / Real.log x ≤ (K + δ * Real.log x) / Real.log x :=
    (div_le_div_iff_of_pos_right hlog).2 hxup
  have hlb : (J - δ * Real.log x) / Real.log x ≤ Real.log (L x) / Real.log x :=
    (div_le_div_iff_of_pos_right hlog).2 hxdown
  have hlb' : (J + (-δ) * Real.log x) / Real.log x ≤ Real.log (L x) / Real.log x := by
    convert hlb using 1; ring
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

private theorem scaleIntegral_div_log_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Tendsto (fun y : ℝ => scaleIntegral μ y / Real.log y) atTop atTop := by
  have hTgt : Tendsto (tailFirstMoment μ) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tailFirstMoment_tendsto_zero μ hμ.1, Eventually.of_forall hμ.tailFirstMoment_pos⟩
  have hinvT : Tendsto (fun y : ℝ => (tailFirstMoment μ y)⁻¹) atTop atTop :=
    hTgt.inv_tendsto_nhdsGT_zero
  have hWlog : Tendsto (fun y : ℝ => tailScaleIntegral μ y / Real.log y) atTop atTop := by
    have hbase := (hinvT.comp Real.tendsto_sqrt_atTop).atTop_mul_const
      (by norm_num : (0 : ℝ) < 1 / 2)
    apply tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hb := Probability.terminal_band_le_log_integral
      (monotone_inv_tailFirstMoment μ hμ) (fun x => inv_pos.mpr (hμ.tailFirstMoment_pos x))
      (A := Real.sqrt y) (y := y) (Real.one_le_sqrt.mpr hy.le)
      (Real.sqrt_le_self_iff.mpr (Or.inr hy.le))
    rw [Real.div_sqrt, Real.log_sqrt (by linarith : (0 : ℝ) ≤ y),
      ← tailScaleIntegral_eq_log_integral] at hb
    have hlog : 0 < Real.log y := Real.log_pos hy
    apply (le_div_iff₀ hlog).2
    change ((tailFirstMoment μ (Real.sqrt y))⁻¹ * (1 / 2)) * Real.log y ≤ _
    convert hb using 1; ring
  have hVW := scaleIntegral_div_tailScaleIntegral_tendsto_one μ hμ
  have hmain := hVW.pos_mul_atTop zero_lt_one hWlog
  apply hmain.congr'
  filter_upwards [(tailScaleIntegral_slowlyVarying_and_tendsto μ hμ).2.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with y hW hlog
  field_simp [hW.ne', hlog.ne']

/-- Source `lem:equiv`: `b n ∼ n E[Y 1{Y ≥ a n}]` and `h n ∼ V(b n)`.
The first two conjuncts give the width scale for either quantile convention;
the last two give the height equivalent for `h` built from either quantile. -/
theorem lem_equiv (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a' : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') :
    Tendsto (fun n : ℕ => centering μ a n / widthScale μ a n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => centering μ a n / widthScale μ a' n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => heightScale μ a' n / scaleIntegral μ (centering μ a n))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => heightScale μ a n / scaleIntegral μ (centering μ a n))
      atTop (𝓝 1) := by
  have haTop := ha.tendsto_atTop hμ
  have haa := centering_div_widthScale_tendsto_one μ hμ ha haTop
  have hwa := widthScale_tendsto_atTop μ hμ ha haTop
  have hwa' := widthScale_offspring_tendsto_atTop μ hμ ha'
  have hda := centering_tendsto_atTop μ hμ ha haTop
  have haa' : Tendsto (fun n : ℕ => centering μ a n / widthScale μ a' n)
      atTop (𝓝 1) := by
    have hT := tailFirstMoment_quantile_ratio hμ ha ha'
    have hmain := haa.mul hT
    simp only [one_mul] at hmain
    apply hmain.congr'
    filter_upwards [eventually_gt_atTop 0,
      hwa'.eventually_gt_atTop 0] with n hn hw
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    unfold widthScale
    field_simp [hnR.ne', (hμ.tailFirstMoment_pos (a n)).ne',
      (hμ.tailFirstMoment_pos (a' n)).ne']
  exact ⟨haa, haa', heightScale_ratio_of_centering μ hμ hda hwa' haa',
    heightScale_ratio_of_centering μ hμ hda hwa haa⟩

private theorem offspringTail_level_ratio {ι : Type*} {l : Filter ι} [NeBot l]
    (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {N u v : ι → ℝ} {c : ℝ}
    (hN : ∀ᶠ i in l, 0 ≤ N i) (hc : 0 < c)
    (_huTop : Tendsto u l atTop) (hvTop : Tendsto v l atTop)
    (hu : Tendsto (fun i => N i * offspringTail μ (u i)) l (𝓝 c))
    (hv : Tendsto (fun i => N i * offspringTail μ (v i)) l (𝓝 c)) :
    Tendsto (fun i => u i / v i) l (𝓝 1) := by
  obtain ⟨hm, L, hmeas, hpos, hL, hmass⟩ := hμ
  have htailpos := (show IsLocalCauchy μ from ⟨hm, L, hmeas, hpos, hL, hmass⟩).offspringTail_pos
  have hscaled : ∀ {lam : ℝ}, 0 < lam →
      Tendsto (fun i => N i * offspringTail μ (lam * v i)) l (𝓝 (c * lam⁻¹)) := by
    intro lam hlam
    have hratio := (offspringTail_ratio_tendsto μ L hmeas hpos hL hmass hlam).comp hvTop
    have hmain := hv.mul hratio
    apply hmain.congr'
    filter_upwards [] with i
    change N i * offspringTail μ (v i) *
      (offspringTail μ (lam * v i) / offspringTail μ (v i)) =
        N i * offspringTail μ (lam * v i)
    field_simp [(htailpos (v i)).ne']
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hevent
  have hfreq : ∃ᶠ i in l, ε ≤ dist (u i / v i) 1 := by
    simpa only [not_lt] using (not_eventually.mp hevent)
  have hpoint : ∀ i : ι, ε ≤ dist (u i / v i) 1 →
      1 + ε ≤ u i / v i ∨ u i / v i ≤ 1 - ε := by
    intro i hi
    rw [Real.dist_eq] at hi
    by_cases hr : 1 ≤ u i / v i
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hi
      linarith
    · right
      have hr' : u i / v i ≤ 1 := le_of_not_ge hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr')] at hi
      linarith
  have hcases := hfreq.mono hpoint
  rw [frequently_or_distrib] at hcases
  rcases hcases with hupper | hlower
  · let lam : ℝ := 1 + ε
    have hlam : 0 < lam := by dsimp [lam]; linarith
    have hlam1 : 1 < lam := by dsimp [lam]; linarith
    let mid : ℝ := (c + c * lam⁻¹) / 2
    have hinv : lam⁻¹ < 1 := (inv_lt_one₀ hlam).mpr hlam1
    have hmid1 : mid < c := by dsimp [mid]; nlinarith
    have hmidinv : c * lam⁻¹ < mid := by dsimp [mid]; nlinarith
    have huSmall := hu.eventually (lt_mem_nhds hmid1)
    have hsBig := (hscaled hlam).eventually (gt_mem_nhds hmidinv)
    obtain ⟨i, hi, hui, hsi, hNi, hvpos⟩ :=
      (hupper.and_eventually (huSmall.and (hsBig.and (hN.and
        (hvTop.eventually_gt_atTop 0))))).exists
    have hle : lam * v i ≤ u i := (le_div_iff₀ hvpos).mp (by simpa only [lam] using hi)
    have hprod : N i * offspringTail μ (u i) ≤ N i * offspringTail μ (lam * v i) :=
      mul_le_mul_of_nonneg_left (antitone_offspringTail μ hle) hNi
    linarith
  · let lam : ℝ := max (1 / 2) (1 - ε / 2)
    have hlam : 0 < lam := by
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
    have hlam1 : lam < 1 := max_lt (by norm_num) (by linarith)
    have hinv : 1 < lam⁻¹ := (one_lt_inv₀ hlam).mpr hlam1
    let mid : ℝ := (c + c * lam⁻¹) / 2
    have hmid1 : c < mid := by dsimp [mid]; nlinarith
    have hmidinv : mid < c * lam⁻¹ := by dsimp [mid]; nlinarith
    have huBig := hu.eventually (gt_mem_nhds hmid1)
    have hsSmall := (hscaled hlam).eventually (lt_mem_nhds hmidinv)
    obtain ⟨i, hi, hui, hsi, hNi, hvpos⟩ :=
      (hlower.and_eventually (huBig.and (hsSmall.and (hN.and
        (hvTop.eventually_gt_atTop 0))))).exists
    have hle : u i ≤ lam * v i := by
      apply (div_le_iff₀ hvpos).mp
      exact hi.trans ((by linarith : 1 - ε ≤ 1 - ε / 2).trans (le_max_right _ _))
    have hprod : N i * offspringTail μ (lam * v i) ≤ N i * offspringTail μ (u i) :=
      mul_le_mul_of_nonneg_left (antitone_offspringTail μ hle) hNi
    linarith

private theorem div_self_add_one_tendsto_one' {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l atTop) : Tendsto (fun i => u i / (u i + 1)) l (𝓝 1) := by
  have hadd : Tendsto (fun i => u i + 1) l atTop := tendsto_atTop_add_const_right l 1 hu
  have hinv : Tendsto (fun i => (u i + 1)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hadd
  have hmain : Tendsto (fun i => 1 - (u i + 1)⁻¹) l (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  apply hmain.congr'
  filter_upwards [hadd.eventually_gt_atTop 0] with i hi
  field_simp [hi.ne']
  ring

private theorem stepQuantile_dilate_ratio (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ => a ⌊lam * x⌋₊ / (lam * a ⌊x⌋₊)) atTop (𝓝 1) := by
  let N : ℝ → ℝ := fun x => (⌊x⌋₊ : ℝ)
  let m : ℝ → ℕ := fun x => ⌊lam * x⌋₊
  let k : ℝ → ℕ := fun x => ⌊x⌋₊
  have hx : Tendsto (fun x : ℝ => lam * x) atTop atTop := tendsto_id.const_mul_atTop hlam
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop
  have hmR : Tendsto (fun x => (m x : ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hkR : Tendsto (fun x => (k x : ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  have hfloor : Tendsto (fun x : ℝ => (m x : ℝ) / (lam * (k x : ℝ))) atTop (𝓝 1) := by
    have hnum : Tendsto (fun x : ℝ => (m x : ℝ) / (lam * x)) atTop (𝓝 1) := by
      simpa only [m, Function.comp_def] using
        (tendsto_nat_floor_div_atTop (R := ℝ)).comp hx
    have hden : Tendsto (fun x : ℝ => (k x : ℝ) / x) atTop (𝓝 1) := by
      simpa only [k] using (tendsto_nat_floor_div_atTop (R := ℝ))
    have hmain : Tendsto ((fun x : ℝ => (m x : ℝ) / (lam * x)) /
      (fun x : ℝ => (k x : ℝ) / x)) atTop (𝓝 1) := by
      simpa only [div_one] using hnum.div hden (one_ne_zero : (1 : ℝ) ≠ 0)
    apply hmain.congr'
    filter_upwards [eventually_gt_atTop 0, hkR.eventually_gt_atTop 0] with x hx hkpos
    change ((m x : ℝ) / (lam * x)) / ((k x : ℝ) / x) =
      (m x : ℝ) / (lam * (k x : ℝ))
    field_simp [hx.ne', hlam.ne', hkpos.ne']
  have hindex : Tendsto (fun x => (k x : ℝ) / (m x : ℝ)) atTop (𝓝 lam⁻¹) := by
    have hi := hfloor.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    have hmain := hi.const_mul lam⁻¹
    simp only [inv_one, mul_one] at hmain
    apply hmain.congr'
    filter_upwards [hkR.eventually_gt_atTop 0, hmR.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with x hkpos hmpos hx
    field_simp [hlam.ne', hkpos.ne', hmpos.ne']
  have hu0 : Tendsto (fun x => (m x : ℝ) * stepTail μ (a (m x))) atTop (𝓝 1) := ha.comp hm
  have hk0 : Tendsto (fun x => (k x : ℝ) * stepTail μ (a (k x))) atTop (𝓝 1) := ha.comp hk
  have hu : Tendsto (fun x => N x * offspringTail μ (a (m x) + 1))
      atTop (𝓝 lam⁻¹) := by
    have hmain : Tendsto (fun x => (k x : ℝ) / (m x : ℝ) *
      ((m x : ℝ) * stepTail μ (a (m x)))) atTop (𝓝 lam⁻¹) := by
      simpa only [mul_one] using hindex.mul hu0
    apply hmain.congr'
    filter_upwards [hmR.eventually_gt_atTop 0] with x hmpos
    change (k x : ℝ) / (m x : ℝ) * ((m x : ℝ) * stepTail μ (a (m x))) =
      (k x : ℝ) * offspringTail μ (a (m x) + 1)
    rw [← stepTail_eq_offspringTail]
    field_simp [hmpos.ne']
  have htail : Tendsto (fun x =>
      offspringTail μ (lam * (a (k x) + 1)) / offspringTail μ (a (k x) + 1))
      atTop (𝓝 lam⁻¹) := by
    have hshift : Tendsto (fun x => a (k x) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 ((ha.tendsto_atTop hμ).comp hk)
    exact (offspringTail_ratio_tendsto μ L hmeas hpos hL hmass hlam).comp hshift
  have hv : Tendsto (fun x => N x * offspringTail μ (lam * (a (k x) + 1)))
      atTop (𝓝 lam⁻¹) := by
    have hkoff : Tendsto (fun x => (k x : ℝ) * offspringTail μ (a (k x) + 1))
        atTop (𝓝 1) := by simpa only [← stepTail_eq_offspringTail] using hk0
    have hmain := hkoff.mul htail
    simp only [one_mul] at hmain
    apply hmain.congr'
    filter_upwards [] with x
    change (k x : ℝ) * offspringTail μ (a (k x) + 1) *
      (offspringTail μ (lam * (a (k x) + 1)) / offspringTail μ (a (k x) + 1)) =
        (k x : ℝ) * offspringTail μ (lam * (a (k x) + 1))
    field_simp [(hμ.offspringTail_pos (a (k x) + 1)).ne']
  have hlevel : Tendsto (fun x => (a (m x) + 1) / (lam * (a (k x) + 1)))
      atTop (𝓝 1) := by
    apply offspringTail_level_ratio μ hμ (c := lam⁻¹) (N := N)
      (u := fun x => a (m x) + 1) (v := fun x => lam * (a (k x) + 1))
    · filter_upwards [] with x; exact Nat.cast_nonneg _
    · exact inv_pos.mpr hlam
    · exact tendsto_atTop_add_const_right atTop 1 ((ha.tendsto_atTop hμ).comp hm)
    · exact (tendsto_atTop_add_const_right atTop 1 ((ha.tendsto_atTop hμ).comp hk)).const_mul_atTop hlam
    · exact hu
    · exact hv
  have hfst : Tendsto (fun x => a (m x) / (a (m x) + 1)) atTop (𝓝 1) :=
    div_self_add_one_tendsto_one' ((ha.tendsto_atTop hμ).comp hm)
  have hinvadd : Tendsto (fun x => (lam * (a (k x) + 1)) / (lam * a (k x)))
      atTop (𝓝 1) := by
    have hi : Tendsto (fun x => (a (k x) / (a (k x) + 1))⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, inv_one] using (div_self_add_one_tendsto_one'
        ((ha.tendsto_atTop hμ).comp hk)).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    apply hi.congr'
    filter_upwards [((ha.tendsto_atTop hμ).comp hk).eventually_gt_atTop 0] with x ha_pos
    change 0 < a (k x) at ha_pos
    field_simp [hlam.ne', ha_pos.ne', (by linarith : a (k x) + 1 ≠ 0)]
  have hmain := hfst.mul (hlevel.mul hinvadd)
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [((ha.tendsto_atTop hμ).comp hm).eventually_gt_atTop 0,
    ((ha.tendsto_atTop hμ).comp hk).eventually_gt_atTop 0] with x hmpos hkpos
  change 0 < a (m x) at hmpos
  change 0 < a (k x) at hkpos
  dsimp only [m, k]
  field_simp [hlam.ne', hmpos.ne', hkpos.ne', (by linarith : a ⌊lam * x⌋₊ + 1 ≠ 0),
    (by linarith : a ⌊x⌋₊ + 1 ≠ 0)]


private theorem stepQuantile_regularlyVaryingOne (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) : SeqRegularlyVaryingOne a := by
  intro lam hlam
  have hraw := stepQuantile_dilate_ratio μ hμ L hmeas hpos hL hmass ha hlam
  have hfloor : Tendsto (fun x : ℝ => lam * (⌊x⌋₊ : ℝ) / (⌊lam * x⌋₊ : ℝ))
      atTop (𝓝 1) := by
    have hnum : Tendsto (fun x : ℝ => (⌊lam * x⌋₊ : ℝ) / (lam * x)) atTop (𝓝 1) := by
      exact (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.const_mul_atTop hlam)
    have hden : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) :=
      tendsto_nat_floor_div_atTop
    have hdiv : Tendsto ((fun x : ℝ => (⌊lam * x⌋₊ : ℝ) / (lam * x)) /
      (fun x : ℝ => (⌊x⌋₊ : ℝ) / x)) atTop (𝓝 1) := by
      simpa only [div_one] using hnum.div hden one_ne_zero
    have hi := hdiv.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    simp only [inv_one] at hi
    apply hi.congr'
    filter_upwards [eventually_gt_atTop 0,
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_nat_floor_atTop).eventually_gt_atTop 0]
      with x hx kpos
    change (((⌊lam * x⌋₊ : ℝ) / (lam * x)) / ((⌊x⌋₊ : ℝ) / x))⁻¹ =
      lam * (⌊x⌋₊ : ℝ) / (⌊lam * x⌋₊ : ℝ)
    field_simp [hx.ne', hlam.ne', kpos.ne']
  have hmain := hraw.mul hfloor
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hlam))).eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_nat_floor_atTop).eventually_gt_atTop 0,
    ((ha.tendsto_atTop hμ).comp tendsto_nat_floor_atTop).eventually_gt_atTop 0]
    with x hmpos hkpos ha_pos
  field_simp [hlam.ne', hmpos.ne', hkpos.ne', ha_pos.ne']

private theorem centering_regularlyVaryingOne (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) : SeqRegularlyVaryingOne (centering μ a) := by
  intro lam hlam
  let m : ℝ → ℕ := fun x => ⌊lam * x⌋₊
  let k : ℝ → ℕ := fun x => ⌊x⌋₊
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hlam)
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop
  have hmR : Tendsto (fun x => (m x : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hkR : Tendsto (fun x => (k x : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  have hraw := stepQuantile_dilate_ratio μ hμ L hmeas hpos hL hmass ha hlam
  have haRatio : Tendsto (fun x => a (m x) / a (k x)) atTop (𝓝 lam) := by
    have h := hraw.const_mul lam
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [((ha.tendsto_atTop hμ).comp hk).eventually_gt_atTop 0] with x ha_pos
    change 0 < a (k x) at ha_pos
    change lam * (a (m x) / (lam * a (k x))) = a (m x) / a (k x)
    field_simp [hlam.ne', ha_pos.ne']
  have hT : Tendsto (fun x => tailFirstMoment μ (a (m x)) / tailFirstMoment μ (a (k x)))
      atTop (𝓝 1) := by
    have h := Probability.slowlyVarying_ratio_of_tendsto_factor
      (measurable_tailFirstMoment μ hμ.1) (Eventually.of_forall hμ.tailFirstMoment_pos)
      (tailFirstMoment_slowlyVarying μ hμ) ((ha.tendsto_atTop hμ).comp hk) haRatio hlam
    apply h.congr'
    filter_upwards [((ha.tendsto_atTop hμ).comp hk).eventually_gt_atTop 0] with x ha_pos
    change 0 < a (k x) at ha_pos
    change tailFirstMoment μ (a (m x) / a (k x) * a (k x)) /
      tailFirstMoment μ (a (k x)) = _
    rw [div_mul_cancel₀ _ ha_pos.ne']
  have hbw := centering_div_widthScale_tendsto_one μ hμ ha (ha.tendsto_atTop hμ)
  have hbm : Tendsto (fun x => centering μ a (m x) /
      ((m x : ℝ) * tailFirstMoment μ (a (m x)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, widthScale] using hbw.comp hm
  have hbk : Tendsto (fun x => (((k x : ℝ) * tailFirstMoment μ (a (k x))) /
      centering μ a (k x))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, widthScale, inv_div, inv_one] using
      (hbw.comp hk).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hmain := hbm.mul (hbk.mul hT)
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [hmR.eventually_gt_atTop 0, hkR.eventually_gt_atTop 0,
    ((centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)).comp hk).eventually_gt_atTop 0]
    with x hmpos hkpos hbpos
  change (centering μ a (m x) / ((m x : ℝ) * tailFirstMoment μ (a (m x)))) *
    (((k x : ℝ) * tailFirstMoment μ (a (k x))) / centering μ a (k x) *
      (tailFirstMoment μ (a (m x)) / tailFirstMoment μ (a (k x)))) =
    (centering μ a (m x) / (m x : ℝ)) / (centering μ a (k x) / (k x : ℝ))
  field_simp [hmpos.ne', hkpos.ne', hbpos.ne',
    (hμ.tailFirstMoment_pos (a (m x))).ne', (hμ.tailFirstMoment_pos (a (k x))).ne']

/-- Source `rk:anbn`, for every witness `L` of the local-Cauchy hypothesis:
`n L(a n) ∼ a n`; `a` and `b` are regularly varying of index one; `b n → ∞`;
`b n ∼ n ℓ⋆(a n)`; `a n / b n → 0`; and `L = o(ℓ⋆)`. -/
theorem rk_anbn (μ : PMF ℕ) (hμ : IsLocalCauchy μ) (L : ℝ → ℝ)
    (hLmeas : Measurable L) (hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => (n : ℝ) * L (a n) / a n) atTop (𝓝 1) ∧
    SeqRegularlyVaryingOne a ∧
    SeqRegularlyVaryingOne (centering μ a) ∧
    Tendsto (centering μ a) atTop atTop ∧
    Tendsto (fun n : ℕ => centering μ a n / ((n : ℝ) * ellStar μ (a n))) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => a n / centering μ a n) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => L x / ellStar μ x) atTop (𝓝 0) := by
  have haTop := ha.tendsto_atTop hμ
  have hLa := ha.mul_witness_div_tendsto_one hμ L hLmeas hLpos hL hmass
  have haR := stepQuantile_regularlyVaryingOne μ hμ L hLmeas hLpos hL hmass ha
  have hbR := centering_regularlyVaryingOne μ hμ L hLmeas hLpos hL hmass ha
  have hbTop := centering_tendsto_atTop μ hμ ha haTop
  have hbw := centering_div_widthScale_tendsto_one μ hμ ha haTop
  have hTE : Tendsto (fun x => tailFirstMoment μ x / ellStar μ x) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      (ellStar_div_tailFirstMoment_tendsto_one μ hμ).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hbEll : Tendsto (fun n : ℕ => centering μ a n / ((n : ℝ) * ellStar μ (a n)))
      atTop (𝓝 1) := by
    have hmain := hbw.mul (hTE.comp haTop)
    simp only [one_mul] at hmain
    apply hmain.congr'
    filter_upwards [eventually_gt_atTop 0, haTop.eventually_ge_atTop 1] with n hn han
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hell := ellStar_pos μ hμ.1 hμ.nonunary han
    change centering μ a n / widthScale μ a n *
      (tailFirstMoment μ (a n) / ellStar μ (a n)) = _
    unfold widthScale
    field_simp [hnpos.ne', hell.ne', (hμ.tailFirstMoment_pos (a n)).ne']
  have hLT := witness_div_tailFirstMoment_tendsto_zero μ hμ.1 L hLmeas hLpos hL hmass
  have hab : Tendsto (fun n : ℕ => a n / centering μ a n) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => a n / ((n : ℝ) * tailFirstMoment μ (a n)))
        atTop (𝓝 0) := by
      have hmain := (hLT.comp haTop).div hLa (one_ne_zero : (1 : ℝ) ≠ 0)
      simp only [zero_div] at hmain
      apply hmain.congr'
      filter_upwards [eventually_gt_atTop 0, haTop.eventually hLpos,
        haTop.eventually_gt_atTop 0] with n hn hLn han
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      change (L (a n) / tailFirstMoment μ (a n)) /
        (((n : ℝ) * L (a n) / a n)) = a n / ((n : ℝ) * tailFirstMoment μ (a n))
      field_simp [hLn.ne', han.ne', hnpos.ne', (hμ.tailFirstMoment_pos (a n)).ne']
    have hwb : Tendsto (fun n => widthScale μ a n / centering μ a n) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using hbw.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    have hmain := hbase.mul hwb
    simp only [zero_mul] at hmain
    apply hmain.congr'
    filter_upwards [eventually_gt_atTop 0, hbTop.eventually_gt_atTop 0] with n hn hb
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    unfold widthScale
    field_simp [hnpos.ne', hb.ne', (hμ.tailFirstMoment_pos (a n)).ne']
  have hLEll : Tendsto (fun x : ℝ => L x / ellStar μ x) atTop (𝓝 0) := by
    have hmain := hLT.mul hTE
    simp only [zero_mul] at hmain
    apply hmain.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hell := ellStar_pos μ hμ.1 hμ.nonunary hx
    field_simp [hell.ne', (hμ.tailFirstMoment_pos x).ne']
  exact ⟨hLa, haR, hbR, hbTop, hbEll, hab, hLEll⟩

private theorem log_quantile_div_log_natCast (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => Real.log (a n) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have haTop := ha.tendsto_atTop hμ
  have hLa := ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass
  have he : Tendsto (fun n => Real.log (L (a n)) / Real.log (a n)) atTop (𝓝 0) :=
    (slowlyVarying_log_div_log hmeas hpos hL).comp haTop
  have hlogr : Tendsto (fun n : ℕ => Real.log ((n : ℝ) * L (a n) / a n)) atTop (𝓝 0) := by
    simpa only [Real.log_one] using hLa.log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlogrdiv : Tendsto (fun n : ℕ => Real.log ((n : ℝ) * L (a n) / a n) /
      Real.log (n : ℝ)) atTop (𝓝 0) := hlogr.div_atTop hlogn
  have hi : Tendsto (fun n => (1 - Real.log (L (a n)) / Real.log (a n))⁻¹)
      atTop (𝓝 1) := by
    simpa only [sub_zero, inv_one] using
      (tendsto_const_nhds.sub he).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hright : Tendsto (fun n : ℕ => 1 -
      Real.log ((n : ℝ) * L (a n) / a n) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlogrdiv
  have hmain := hi.mul hright
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ), haTop.eventually_gt_atTop 1,
    haTop.eventually hpos, he.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hn han hLn helt
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hnR).ne'
  have hloga_ne : Real.log (a n) ≠ 0 := (Real.log_pos han).ne'
  have hden : 1 - Real.log (L (a n)) / Real.log (a n) ≠ 0 := by linarith
  have hsub : -Real.log (L (a n)) + Real.log (a n) ≠ 0 := by
    have hlt := (div_lt_iff₀ (Real.log_pos han)).mp helt
    simp only [one_mul] at hlt
    linarith
  have hlogeq : Real.log ((n : ℝ) * L (a n) / a n) =
      Real.log (n : ℝ) + Real.log (L (a n)) - Real.log (a n) := by
    rw [Real.log_div (mul_ne_zero hnpos.ne' hLn.ne') (by linarith : a n ≠ 0),
      Real.log_mul hnpos.ne' hLn.ne']
  change (1 - Real.log (L (a n)) / Real.log (a n))⁻¹ *
    (1 - Real.log ((n : ℝ) * L (a n) / a n) / Real.log (n : ℝ)) =
      Real.log (a n) / Real.log (n : ℝ)
  rw [hlogeq]
  field_simp [hden, hsub, hlogn_ne, hloga_ne]
  calc
    _ = (-Real.log (L (a n)) + Real.log (a n)) *
      (-Real.log (L (a n)) + Real.log (a n))⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ hsub

/-- Source `eq:hnbn` and the preceding sentence (948–969): `b n = o(n)`,
`log (b n) ∼ log n`, and `h n / log n → ∞`. -/
theorem scale_orders (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a' : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') :
    Tendsto (fun n : ℕ => centering μ a n / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.log (centering μ a n) / Real.log (n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => heightScale μ a' n / Real.log (n : ℝ)) atTop atTop := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  have haTop := ha.tendsto_atTop hμ
  have hbTop := centering_tendsto_atTop μ hμ ha haTop
  have hbw := centering_div_widthScale_tendsto_one μ hμ ha haTop
  have hrk := rk_anbn μ hμ L hmeas hpos hL hmass ha
  have hbn : Tendsto (fun n : ℕ => centering μ a n / (n : ℝ)) atTop (𝓝 0) := by
    have hTa := (tailFirstMoment_tendsto_zero μ hμ.1).comp haTop
    have hmain := hbw.mul hTa
    simp only [one_mul] at hmain
    apply hmain.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    change centering μ a n / widthScale μ a n * tailFirstMoment μ (a n) = _
    unfold widthScale
    field_simp [hnpos.ne', (hμ.tailFirstMoment_pos (a n)).ne']
  have hloga := log_quantile_div_log_natCast μ hμ L hmeas hpos hL hmass ha
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hBlog : Tendsto (fun n : ℕ => Real.log (centering μ a n) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hloga tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (1 : ℕ), haTop.eventually_gt_atTop 0,
        hbTop.eventually_gt_atTop 0,
        hrk.2.2.2.2.2.1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with n hn ha_pos hb hab
      have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hale : a n ≤ centering μ a n := by
        simpa only [one_mul] using ((div_lt_iff₀ hb).mp hab).le
      exact (div_le_div_iff_of_pos_right (Real.log_pos hnR)).2
        (Real.log_le_log ha_pos hale)
    · filter_upwards [eventually_gt_atTop (1 : ℕ), hbTop.eventually_gt_atTop 0,
        hbn.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hb hbn_n
      have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hble : centering μ a n ≤ (n : ℝ) := by
        simpa only [one_mul] using ((div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mp hbn_n).le
      exact (div_le_one (Real.log_pos hnR)).2 (Real.log_le_log hb hble)
  have hhV := (lem_equiv μ hμ ha ha').2.2.1
  have hVlogb := (scaleIntegral_div_log_tendsto_atTop μ hμ).comp hbTop
  have hmain := (hhV.pos_mul_atTop zero_lt_one hVlogb).atTop_mul_pos zero_lt_one hBlog
  refine ⟨hbn, hBlog, ?_⟩
  apply hmain.congr'
  filter_upwards [(scaleIntegral_tendsto_atTop μ hμ.1 hμ.nonunary).comp hbTop |>.eventually_gt_atTop 0,
    hlogn.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hbTop).eventually_gt_atTop 0] with n hV hlogn_pos hlogb_pos
  change 0 < scaleIntegral μ (centering μ a n) at hV
  change 0 < Real.log (centering μ a n) at hlogb_pos
  change (heightScale μ a' n / scaleIntegral μ (centering μ a n)) *
    (scaleIntegral μ (centering μ a n) / Real.log (centering μ a n)) *
    (Real.log (centering μ a n) / Real.log (n : ℝ)) = _
  field_simp [hV.ne', hlogn_pos.ne', hlogb_pos.ne']

/-- Source `lem:cvproba`, with `Q_x = P(Height ≥ x) = survival μ ⌈x⌉₊` at a real
threshold `x` (heights are integers; `survival μ 0 = 1`). Stated for the height
scale built from the introduction quantile `a'`, as in `eq:hn`. -/
theorem lem_cvproba (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a' : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      centering μ a n * survival μ ⌈(1 + ε) * heightScale μ a' n⌉₊) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      centering μ a n * survival μ ⌈(1 - ε) * heightScale μ a' n⌉₊) atTop atTop := by
  exact survival_height_threshold_limits μ hμ (scaleIntegral_slowlyVarying μ hμ)
    (centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ))
    (lem_equiv μ hμ ha ha').2.2.1 hε

/-- Source `lem:cvproba`, reading `h` as built from the increment quantile `a`. -/
theorem lem_cvproba_step (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      centering μ a n * survival μ ⌈(1 + ε) * heightScale μ a n⌉₊) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      centering μ a n * survival μ ⌈(1 - ε) * heightScale μ a n⌉₊) atTop atTop := by
  have haTop := ha.tendsto_atTop hμ
  have hc := centering_tendsto_atTop μ hμ ha haTop
  have hw := widthScale_tendsto_atTop μ hμ ha haTop
  have hcw := centering_div_widthScale_tendsto_one μ hμ ha haTop
  exact survival_height_threshold_limits μ hμ (scaleIntegral_slowlyVarying μ hμ) hc
    (heightScale_ratio_of_centering μ hμ hc hw hcw) hε

end CriticalTrees.Cauchy
