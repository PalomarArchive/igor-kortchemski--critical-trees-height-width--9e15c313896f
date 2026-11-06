module

public import CriticalTrees.StableTrees.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Analytic ingredients for the explicit Cauchy examples

These results concern explicit real functions only. They do not assert the
coefficient-to-tail comparison or the existence of an offspring law.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Powers preserve a ratio equivalent when both bases are eventually positive. -/
theorem rpow_ratio_tendsto_one {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : ∀ᶠ i in l, 0 < u i) (hv : ∀ᶠ i in l, 0 < v i)
    (h : Tendsto (fun i => u i / v i) l (𝓝 1)) (p : ℝ) :
    Tendsto (fun i => (u i) ^ p / (v i) ^ p) l (𝓝 1) := by
  have hp := h.rpow_const (p := p) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at hp
  apply hp.congr'
  filter_upwards [hu, hv] with i hui hvi
  exact Real.div_rpow hui.le hvi.le p

/-- Equivalent positive divergent arguments have equivalent logarithms. -/
theorem log_ratio_tendsto_one {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l atTop) (hv : Tendsto v l atTop)
    (h : Tendsto (fun i => u i / v i) l (𝓝 1)) :
    Tendsto (fun i => Real.log (u i) / Real.log (v i)) l (𝓝 1) := by
  have hlog : Tendsto (fun i => Real.log (u i / v i)) l (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h
  have hinv : Tendsto (fun i => (Real.log (v i))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hv)
  have hmain := (hlog.mul hinv).add_const 1
  simp only [mul_zero, zero_add] at hmain
  apply hmain.congr'
  filter_upwards [hu.eventually_gt_atTop 0, hv.eventually_gt_atTop 1] with i hui hvi
  have hvpos : 0 < v i := zero_lt_one.trans hvi
  rw [Real.log_div hui.ne' hvpos.ne']
  have hlogne := (Real.log_pos hvi).ne'
  field_simp
  ring

/-- Multiplying a large argument by a fixed positive constant does not change
its logarithm to first order. -/
theorem log_mul_div_log_tendsto_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log (c * x) / Real.log x) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hmain := (hinv.const_mul (Real.log c)).add_const 1
  simp only [mul_zero, zero_add] at hmain
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Real.log_mul hc.ne' (zero_lt_one.trans hx).ne']
  field_simp [(Real.log_pos hx).ne']

theorem log_rpow_slowlyVarying (p : ℝ) :
    StableTrees.SlowlyVarying (fun x : ℝ => (Real.log x) ^ p) := by
  intro c hc
  apply rpow_ratio_tendsto_one ?_ ?_ (log_mul_div_log_tendsto_one hc) p
  · exact (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually_gt_atTop 0
  · exact Real.tendsto_log_atTop.eventually_gt_atTop 0

/-- A primitive valid on the positive-logarithm domain. -/
theorem hasDerivAt_log_rpow_div {p x : ℝ} (hp : p ≠ 0) (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => (Real.log t) ^ p / p)
      ((Real.log x) ^ (p - 1) / x) x := by
  have hd := ((Real.hasDerivAt_log (zero_lt_one.trans hx).ne').rpow_const (p := p)
    (Or.inl (Real.log_pos hx).ne')).div_const p
  convert hd using 1
  field_simp [hp]

/-- Exact finite-interval log-power integral, with the lower endpoint kept
strictly above the logarithmic singularity. -/
theorem integral_log_rpow_div {p a b : ℝ} (hp : p ≠ 0) (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, (Real.log t) ^ (p - 1) / t) =
      (Real.log b) ^ p / p - (Real.log a) ^ p / p := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_log_rpow_div hp (ha.trans_le hx.1)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div
    · exact ((Real.continuousOn_log.mono (by
        intro x hx
        exact (zero_lt_one.trans (ha.trans_le hx.1)).ne')).rpow_const
          (fun x hx => Or.inl (Real.log_pos (ha.trans_le hx.1)).ne'))
    · exact continuousOn_id
    · intro x hx
      exact (zero_lt_one.trans (ha.trans_le hx.1)).ne'

/-- The explicit tail integral underlying Example 1 (as an improper limit). -/
theorem logPower_tail_integral_tendsto {β a : ℝ} (hβ : 0 < β) (ha : 1 < a) :
    Tendsto (fun b : ℝ => ∫ t in a..b, β * (Real.log t) ^ (-1 - β) / t)
      atTop (𝓝 ((Real.log a) ^ (-β))) := by
  have hpow : Tendsto (fun b : ℝ => (Real.log b) ^ (-β)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hβ).comp Real.tendsto_log_atTop
  have hmain := (tendsto_const_nhds (x := (Real.log a) ^ (-β))).sub hpow
  simp only [sub_zero] at hmain
  apply hmain.congr'
  filter_upwards [eventually_ge_atTop a] with b hab
  rw [show (fun t : ℝ => β * (Real.log t) ^ (-1 - β) / t) =
      (fun t : ℝ => β * ((Real.log t) ^ ((-β) - 1) / t)) by
    funext t
    rw [show -1 - β = -β - 1 by ring]
    ring]
  rw [intervalIntegral.integral_const_mul,
    integral_log_rpow_div (neg_ne_zero.mpr hβ.ne') ha hab]
  field_simp
  ring

/-- The explicit cumulative integral underlying Example 1. -/
theorem logPower_scale_integral_tendsto {β a : ℝ} (hβ : 0 < β) (ha : 1 < a) :
    Tendsto (fun b : ℝ => (∫ t in a..b, (Real.log t) ^ β / t) /
      ((Real.log b) ^ (1 + β) / (1 + β))) atTop (𝓝 1) := by
  have hp : 0 < 1 + β := by linarith
  have hden : Tendsto (fun b : ℝ => (Real.log b) ^ (1 + β) / (1 + β)) atTop atTop :=
    ((tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop).atTop_div_const hp
  have hc := (tendsto_const_nhds (x := (Real.log a) ^ (1 + β) / (1 + β))).div_atTop hden
  have hmain := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  simp only [sub_zero] at hmain
  apply hmain.congr'
  filter_upwards [eventually_ge_atTop a, hden.eventually_gt_atTop 0] with b hab hb
  have hint := integral_log_rpow_div hp.ne' ha hab
  simp only [show (1 + β) - 1 = β by ring] at hint
  rw [hint, sub_div, div_self hb.ne']

/-- Zero iterations is the identity; in particular iteration one is `log`. -/
noncomputable def iteratedLog : ℕ → ℝ → ℝ
  | 0 => id
  | k + 1 => fun x => Real.log (iteratedLog k x)

@[simp] theorem iteratedLog_zero (x : ℝ) : iteratedLog 0 x = x := rfl

@[simp] theorem iteratedLog_succ (k : ℕ) (x : ℝ) :
    iteratedLog (k + 1) x = Real.log (iteratedLog k x) := rfl

theorem iteratedLog_tendsto_atTop (k : ℕ) : Tendsto (iteratedLog k) atTop atTop := by
  induction k with
  | zero => exact tendsto_id
  | succ k hk => exact Real.tendsto_log_atTop.comp hk

theorem iteratedLog_eventually_pos (k : ℕ) : ∀ᶠ x : ℝ in atTop, 0 < iteratedLog k x :=
  (iteratedLog_tendsto_atTop k).eventually_gt_atTop 0

/-- The sole log comparison needed to pass from an implicit scale to every
fixed iterated logarithm. -/
theorem iteratedLog_ratio_tendsto_one {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l atTop) (hv : Tendsto v l atTop)
    (h : Tendsto (fun i => Real.log (u i) / Real.log (v i)) l (𝓝 1))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun i => iteratedLog k (u i) / iteratedLog k (v i)) l (𝓝 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simpa [iteratedLog] using h
  | succ j hj =>
    exact log_ratio_tendsto_one ((iteratedLog_tendsto_atTop (1 + j)).comp hu)
      ((iteratedLog_tendsto_atTop (1 + j)).comp hv) hj

theorem iteratedLog_slowlyVarying {k : ℕ} (hk : 1 ≤ k) :
    StableTrees.SlowlyVarying (iteratedLog k) := by
  intro c hc
  exact iteratedLog_ratio_tendsto_one (tendsto_id.const_mul_atTop hc) tendsto_id
    (log_mul_div_log_tendsto_one hc) hk

end CriticalTrees.Cauchy
