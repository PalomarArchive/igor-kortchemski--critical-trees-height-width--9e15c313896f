module

public import CriticalTrees.Cauchy.ResidualRegularity
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! # The printed derivative route to the survival ratio estimate

This file follows the proof of `lem:1` through the termwise derivative of the
residual series and the integral of its logarithmic derivative.  Only the
non-strict logarithmic derivative inequality is available in the stated
generality: for example, a critical law supported on `{0, 2}` has
`ell μ s = (μ 0).toReal * s`, hence equality throughout.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

/-- The derivative series of the residual, before identifying it with `deriv`. -/
noncomputable def ellSeriesDeriv (μ : PMF ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, tailCoefficient μ k * ((k + 1 : ℕ) * (1 - s) ^ k)

/-- A convenient summable geometric majorant on intervals bounded away from zero. -/
private noncomputable def derivBound (r : ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℕ) * r ^ k

private theorem summable_derivBound {r : ℝ} (hr : 0 ≤ r) (hrone : r < 1) :
    Summable (derivBound r) := by
  have hpow : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    simpa only [pow_one, Nat.cast_ofNat] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hrone))
  have hadd := hpow.add (summable_geometric_of_lt_one hr hrone)
  apply hadd.congr
  intro k
  simp only [derivBound, Nat.cast_add, Nat.cast_one]
  ring

private theorem tailCoefficient_le_one (μ : PMF ℕ) (k : ℕ) : tailCoefficient μ k ≤ 1 := by
  change (μ.toMeasure {j : ℕ | k + 2 ≤ j}).toReal ≤ 1
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one : μ.toMeasure {j : ℕ | k + 2 ≤ j} ≤ 1)

private theorem hasDerivAt_residual_term (μ : PMF ℕ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun z => tailCoefficient μ k * (1 - (1 - z) ^ (k + 1)))
      (tailCoefficient μ k * ((k + 1 : ℕ) * (1 - s) ^ k)) s := by
  have hbase : HasDerivAt (fun z : ℝ => 1 - z) (-1) s :=
    (hasDerivAt_id s).const_sub 1
  have hpow := hbase.pow (k + 1)
  have h := (hpow.const_sub 1).const_mul (tailCoefficient μ k)
  convert h using 1
  push_cast
  ring

private theorem norm_residual_deriv_term_le (μ : PMF ℕ) (k : ℕ) {a s : ℝ}
    (_ha : 0 ≤ 1 - a) (has : a ≤ s) (hsone : s ≤ 1) :
    ‖tailCoefficient μ k * ((k + 1 : ℕ) * (1 - s) ^ k)‖ ≤ derivBound (1 - a) k := by
  have hbase : 0 ≤ 1 - s := sub_nonneg.mpr hsone
  have hpow : (1 - s) ^ k ≤ (1 - a) ^ k :=
    pow_le_pow_left₀ hbase (sub_le_sub_left has 1) k
  have hfactor : 0 ≤ ((k + 1 : ℕ) : ℝ) * (1 - s) ^ k :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase _)
  have hnonneg : 0 ≤ tailCoefficient μ k * ((k + 1 : ℕ) * (1 - s) ^ k) :=
    mul_nonneg (tailCoefficient_nonneg μ k) hfactor
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc
    _ ≤ 1 * (((k + 1 : ℕ) : ℝ) * (1 - s) ^ k) :=
      mul_le_mul_of_nonneg_right (tailCoefficient_le_one μ k) hfactor
    _ ≤ 1 * (((k + 1 : ℕ) : ℝ) * (1 - a) ^ k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) zero_le_one
    _ = derivBound (1 - a) k := by simp [derivBound]

private theorem summable_ellSeriesDeriv_terms (μ : PMF ℕ) {s : ℝ}
    (hs : 0 < s) (hsone : s ≤ 1) :
    Summable (fun k : ℕ => tailCoefficient μ k * ((k + 1 : ℕ) * (1 - s) ^ k)) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (tailCoefficient_nonneg μ k)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hsone) _))) (fun k => ?_)
    (summable_derivBound (sub_nonneg.mpr hsone) (sub_lt_self 1 hs))
  have hnonneg : 0 ≤ tailCoefficient μ k * ((k + 1 : ℕ) * (1 - s) ^ k) :=
    mul_nonneg (tailCoefficient_nonneg μ k)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hsone) _))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg, derivBound] using
    norm_residual_deriv_term_le μ k (a := s) (sub_nonneg.mpr hsone) le_rfl hsone

/-- The residual is differentiable on `(0,1)`, with the expected termwise derivative. -/
theorem hasDerivAt_ell (μ : PMF ℕ) (hm : Law.IsCritical μ) {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    HasDerivAt (ell μ) (ellSeriesDeriv μ s) s := by
  let a := s / 2
  have ha : 0 ≤ 1 - a := by dsimp [a]; linarith
  have hsI : s ∈ Set.Ioo a 1 := by dsimp [a]; constructor <;> linarith
  have h := hasDerivAt_tsum_of_isPreconnected
    (u := derivBound (1 - a)) (t := Set.Ioo a 1)
    (g := fun k z => tailCoefficient μ k * (1 - (1 - z) ^ (k + 1)))
    (g' := fun k z => tailCoefficient μ k * ((k + 1 : ℕ) * (1 - z) ^ k))
    (summable_derivBound ha (by dsimp [a]; linarith))
    isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_residual_term μ k y)
    (fun k y hy => norm_residual_deriv_term_le μ k ha hy.1.le hy.2.le)
    hsI (summable_residual_series μ hm hs.le hsone.le) hsI
  unfold ellSeriesDeriv
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hsI] with z hz
  exact ell_eq_tail_series μ hm (by dsimp [a] at hz; linarith [hz.1]) hz.2.le

/-- The ordinary derivative of the residual series on `(0,1)`. -/
theorem deriv_ell (μ : PMF ℕ) (hm : Law.IsCritical μ) {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    deriv (ell μ) s = ellSeriesDeriv μ s :=
  (hasDerivAt_ell μ hm hs hsone).deriv

/-- The local uniform bounds also make the derivative series continuous. -/
private theorem continuousOn_ellSeriesDeriv (μ : PMF ℕ) {a : ℝ}
    (ha : 0 < a) (haone : a < 1) :
    ContinuousOn (ellSeriesDeriv μ) (Set.Ioc a 1) := by
  apply continuousOn_tsum (u := derivBound (1 - a))
  · intro k
    exact (continuous_const.mul
      (continuous_const.mul ((continuous_const.sub continuous_id).pow k))).continuousOn
  · exact summable_derivBound (by linarith) (by linarith)
  · intro k s hs
    exact norm_residual_deriv_term_le μ k (by linarith) hs.1.le hs.2

/-- Finite Bernoulli inequality in the form comparing each residual term with
its derivative. -/
private theorem bernoulli_derivative_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    (k + 1 : ℕ) * s * (1 - s) ^ k ≤ 1 - (1 - s) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hr : 0 ≤ 1 - s := sub_nonneg.mpr hsone
      have hpow : (1 - s) ^ (k + 1) ≤ 1 := pow_le_one₀ hr (by linarith)
      have hmul := mul_le_mul_of_nonneg_right ih hr
      have hadd := mul_le_mul_of_nonneg_left hpow hs
      simp only [pow_succ] at hmul hadd ⊢
      push_cast at ih hmul hadd ⊢
      ring_nf at hmul hadd ⊢
      nlinarith

/-- The non-strict logarithmic derivative inequality from the printed proof.
Strictness is not uniform over all non-unary critical laws. -/
theorem deriv_ell_mul_self_le (μ : PMF ℕ) (hm : Law.IsCritical μ) {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    deriv (ell μ) s * s ≤ ell μ s := by
  rw [deriv_ell μ hm hs hsone, ell_eq_tail_series μ hm hs.le hsone.le,
    ellSeriesDeriv, ← tsum_mul_right]
  apply ((summable_ellSeriesDeriv_terms μ hs hsone.le).mul_right s).tsum_le_tsum _
    (summable_residual_series μ hm hs.le hsone.le)
  intro k
  have h := mul_le_mul_of_nonneg_left (bernoulli_derivative_le k hs.le hsone.le)
    (tailCoefficient_nonneg μ k)
  push_cast at h ⊢
  nlinarith


/-- Integration of the logarithmic derivative inequality. -/
theorem log_ell_div_le_log_div (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.log (ell μ y / ell μ x) ≤ Real.log (y / x) := by
  have hypos : 0 < y := hx.trans_le hxy
  have hunit : Set.Icc x y ⊆ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨hx.le.trans hz.1, hz.2.trans hy⟩
  have hsub : Set.Icc x y ⊆ Set.Ioc (x / 2) 1 := by
    intro z hz
    exact ⟨by linarith [hz.1], hz.2.trans hy⟩
  have hepos (z : ℝ) (hz : z ∈ Set.Icc x y) : 0 < ell μ z :=
    ell_pos μ hm hne (hx.trans_le hz.1) (hz.2.trans hy)
  have hlogcont : ContinuousOn (fun z => Real.log (ell μ z)) (Set.Icc x y) :=
    ((continuousOn_ell μ hm).mono hunit).log (fun z hz => (hepos z hz).ne')
  have hdcont : ContinuousOn (ellSeriesDeriv μ) (Set.Icc x y) :=
    (continuousOn_ellSeriesDeriv μ (by positivity : 0 < x / 2) (by linarith)).mono hsub
  have hecont : ContinuousOn (ell μ) (Set.Icc x y) := (continuousOn_ell μ hm).mono hunit
  have hint : IntervalIntegrable (fun z => ellSeriesDeriv μ z / ell μ z) volume x y :=
    (hdcont.div hecont (fun z hz => (hepos z hz).ne')).intervalIntegrable_of_Icc hxy
  have hinv : IntervalIntegrable (fun z : ℝ => z⁻¹) volume x y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hxy
    apply continuousOn_id.inv₀
    intro z hz
    exact (hx.trans_le hz.1).ne'
  have hftc : (∫ z in x..y, ellSeriesDeriv μ z / ell μ z) =
      Real.log (ell μ y) - Real.log (ell μ x) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hlogcont
    intro z hz
    have hzpos : 0 < z := hx.trans hz.1
    have hzle : z ≤ 1 := hz.2.le.trans hy
    have hzone : z < 1 := hz.2.trans_le hy
    exact (hasDerivAt_ell μ hm hzpos hzone).log (ell_pos μ hm hne hzpos hzle).ne'
    exact hint
  have hmono : (∫ z in x..y, ellSeriesDeriv μ z / ell μ z) ≤ ∫ z in x..y, z⁻¹ := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hxy hint hinv
    intro z hz
    have hzpos : 0 < z := hx.trans hz.1
    have hzone : z < 1 := hz.2.trans_le hy
    have hzle : z ≤ 1 := hzone.le
    have hderiv := deriv_ell_mul_self_le μ hm hzpos hzone
    rw [deriv_ell μ hm hzpos hzone] at hderiv
    have hdiv : ellSeriesDeriv μ z / ell μ z ≤ 1 / z := by
      apply (div_le_div_iff₀ (ell_pos μ hm hne hzpos hzle) hzpos).mpr
      simpa only [one_mul] using hderiv
    simpa only [one_div] using hdiv
  rw [hftc, integral_inv_of_pos hx hypos] at hmono
  rw [Real.log_div hypos.ne' hx.ne'] at hmono
  rw [Real.log_div (hepos y ⟨hxy, le_rfl⟩).ne' (hepos x ⟨le_rfl, hxy⟩).ne']
  rw [Real.log_div hypos.ne' hx.ne']
  exact hmono

/-- The integrated residual ratio estimate in the proof of `lem:1`. -/
theorem ell_div_le_div (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ell μ y / ell μ x ≤ y / x := by
  have hypos : 0 < y := hx.trans_le hxy
  have hex : 0 < ell μ x := ell_pos μ hm hne hx (hxy.trans hy)
  have hey : 0 < ell μ y := ell_pos μ hm hne hypos hy
  have h := Real.exp_le_exp.mpr (log_ell_div_le_log_div μ hm hne hx hxy hy)
  rwa [Real.exp_log (div_pos hey hex), Real.exp_log (div_pos hypos hx)] at h


/-- A secant bound for the exponential on a bounded positive interval. -/
private theorem exp_le_one_add_mul_of_le {M z : ℝ} (hM : 0 < M)
    (hz : 0 ≤ z) (hzM : z ≤ M) :
    Real.exp z ≤ 1 + ((Real.exp M - 1) / M) * z := by
  rcases hz.eq_or_lt with rfl | hzpos
  · simp
  have hsec := convexOn_exp.secant_mono (a := (0 : ℝ)) (x := z) (y := M)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hzpos.ne' hM.ne' hzM
  simp only [Real.exp_zero, sub_zero] at hsec
  have hmul := mul_le_mul_of_nonneg_right hsec hz
  rw [div_mul_cancel₀ _ hzpos.ne'] at hmul
  linarith

/-- The residual-ratio exponential bound obtained from the integrated
logarithmic inequality and the survival recurrence. -/
theorem ell_survival_div_le_exp (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    (n : ℕ) :
    ell μ (survival μ n) / ell μ (survival μ (n + 1)) ≤
      Real.exp (ell μ (survival μ n) / (1 - ell μ (survival μ n))) := by
  let q := survival μ n
  let qnext := survival μ (n + 1)
  let t := ell μ q
  let u := ell μ qnext
  have hq : 0 < q := survival_pos μ hm n
  have hqnext : 0 < qnext := survival_pos μ hm (n + 1)
  have hqn : qnext ≤ q := antitone_survival μ (Nat.le_succ n)
  have ht : 0 < t := ell_pos μ hm hne hq (survival_le_one μ n)
  have hu : 0 < u := ell_pos μ hm hne hqnext (survival_le_one μ (n + 1))
  have htbound : t ≤ (μ 0).toReal := ell_le_zero_atom μ hm hq.le (survival_le_one μ n)
  have hone : 0 < 1 - t := sub_pos.mpr (htbound.trans_lt (zero_atom_lt_one μ hm))
  have hlog := log_ell_div_le_log_div μ hm hne hqnext hqn (survival_le_one μ n)
  have hlog' : Real.log (t / u) ≤ q / qnext - 1 :=
    hlog.trans (Real.log_le_sub_one_of_pos (div_pos hq hqnext))
  have hexp := Real.exp_le_exp.mpr hlog'
  rw [Real.exp_log (div_pos ht hu)] at hexp
  have hrec : qnext = q * (1 - t) := survival_succ μ n
  have hid : q / qnext - 1 = t / (1 - t) := by
    rw [hrec]
    field_simp [hq.ne', hone.ne']
    ring
  change t / u ≤ Real.exp (t / (1 - t))
  rwa [← hid]

/-- The printed derivative-route proof of `lem:1`.  It is independent of the
Bernoulli-cross proof in `SurvivalEstimate.lean`; the final explicit constant
is not intended to be optimal. -/
theorem exists_survival_ratio_bound_derivativeRoute (μ : PMF ℕ)
    (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (1 - ell μ (survival μ n))⁻¹ *
        (ell μ (survival μ n) / ell μ (survival μ (n + 1))) ≤
          1 + C * ell μ (survival μ n) := by
  let b := (μ 0).toReal
  have hb : 0 < b := by
    simpa only [b, ell_one] using ell_pos μ hm hne zero_lt_one le_rfl
  have hbone : b < 1 := zero_atom_lt_one μ hm
  have hbpos : 0 < 1 - b := sub_pos.mpr hbone
  let M := b / (1 - b)
  have hM : 0 < M := div_pos hb hbpos
  let C₀ := (Real.exp M - 1) / M
  have hC₀ : 0 < C₀ := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)) hM
  let C' := C₀ / (1 - b)
  have hC' : 0 < C' := div_pos hC₀ hbpos
  let C := (1 + C') / (1 - b)
  have hC : 0 < C := div_pos (by positivity) hbpos
  refine ⟨C, hC, fun n => ?_⟩
  let t := ell μ (survival μ n)
  have hq : 0 < survival μ n := survival_pos μ hm n
  have ht : 0 < t := ell_pos μ hm hne hq (survival_le_one μ n)
  have htb : t ≤ b := ell_le_zero_atom μ hm hq.le (survival_le_one μ n)
  have hone : 0 < 1 - t := sub_pos.mpr (htb.trans_lt hbone)
  have hz : 0 ≤ t / (1 - t) := div_nonneg ht.le hone.le
  have hzM : t / (1 - t) ≤ M := by
    apply (div_le_div_iff₀ hone hbpos).mpr
    nlinarith
  have hexp₀ := exp_le_one_add_mul_of_le hM hz hzM
  have hz' : t / (1 - t) ≤ t / (1 - b) :=
    div_le_div_of_nonneg_left ht.le hbpos (by linarith)
  have hexp : Real.exp (t / (1 - t)) ≤ 1 + C' * t := by
    calc
      _ ≤ 1 + C₀ * (t / (1 - t)) := by simpa only [C₀] using hexp₀
      _ ≤ 1 + C₀ * (t / (1 - b)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hz' hC₀.le) 1
      _ = 1 + C' * t := by dsimp [C']; ring
  have hratio : t / ell μ (survival μ (n + 1)) ≤ 1 + C' * t :=
    (ell_survival_div_le_exp μ hm hne n).trans hexp
  have hprod := mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hone.le)
  have hcoeff : (1 + C') / (1 - t) ≤ C := by
    apply div_le_div_of_nonneg_left (by positivity) hbpos
    exact sub_le_sub_left htb 1
  have hid : (1 - t)⁻¹ * (1 + C' * t) = 1 + ((1 + C') / (1 - t)) * t := by
    field_simp [hone.ne']
    ring
  change (1 - t)⁻¹ * (t / ell μ (survival μ (n + 1))) ≤ 1 + C * t
  calc
    _ ≤ (1 - t)⁻¹ * (1 + C' * t) := hprod
    _ = 1 + ((1 + C') / (1 - t)) * t := hid
    _ ≤ 1 + C * t := add_le_add_right (mul_le_mul_of_nonneg_right hcoeff ht.le) 1

end CriticalTrees.Cauchy
