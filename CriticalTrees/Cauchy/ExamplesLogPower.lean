module

public import CriticalTrees.Cauchy.ExamplesAnalysis
public import CriticalTrees.Cauchy.ExamplesTailComparison
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Summability and tail integrals for the first explicit example

The lower cutoff is above one. No choice of mass at zero or one, and no
offspring law, is made here.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem hasDerivAt_neg_log_rpow {β x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => -(Real.log t) ^ (-β))
      (β * (Real.log x) ^ (-1 - β) / x) x := by
  have hd := ((Real.hasDerivAt_log (zero_lt_one.trans hx).ne').rpow_const
    (p := -β) (Or.inl (Real.log_pos hx).ne')).neg
  convert hd using 1
  rw [show -1 - β = -β - 1 by ring]
  ring

theorem integrableOn_logPower_tail {β a : ℝ} (hβ : 0 < β) (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => β * (Real.log t) ^ (-1 - β) / t) (Set.Ioi a) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => hasDerivAt_neg_log_rpow (ha.trans_le hx))
  · intro x hx
    exact div_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (Real.log_pos (ha.trans hx)).le _))
      (zero_lt_one.trans (ha.trans hx)).le
  · simpa only [neg_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hβ).comp Real.tendsto_log_atTop).neg

theorem integral_Ioi_logPower_tail {β a : ℝ} (hβ : 0 < β) (ha : 1 < a) :
    (∫ t in Set.Ioi a, β * (Real.log t) ^ (-1 - β) / t) = (Real.log a) ^ (-β) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => hasDerivAt_neg_log_rpow (β := β) (ha.trans_le hx))
    (integrableOn_logPower_tail hβ ha)
    (((tendsto_rpow_neg_atTop hβ).comp Real.tendsto_log_atTop).neg)
  simpa only [Function.comp_def, neg_zero, zero_sub, neg_neg] using h

theorem antitoneOn_logPower_tail {β a : ℝ} (hβ : 0 < β) (ha : 1 < a) :
    AntitoneOn (fun t : ℝ => β * (Real.log t) ^ (-1 - β) / t) (Set.Ici a) := by
  intro x hx y hy hxy
  have hx1 := ha.trans_le hx
  have hy1 := ha.trans_le hy
  have hpow : (Real.log y) ^ (-1 - β) ≤ (Real.log x) ^ (-1 - β) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos hx1)
      (Real.log_le_log (zero_lt_one.trans hx1) hxy) (by linarith)
  exact div_le_div₀ (mul_nonneg hβ.le (Real.rpow_nonneg (Real.log_pos hx1).le _)) (mul_le_mul_of_nonneg_left hpow hβ.le)
    (zero_lt_one.trans hx1) hxy

theorem summable_logPower_tail {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => β * (Real.log (n : ℝ)) ^ (-1 - β) / (n : ℝ)) := by
  apply AntitoneOn.summable_of_integrableOn_Ioi (N := 2)
    (antitoneOn_logPower_tail hβ (by norm_num))
    (integrableOn_logPower_tail hβ (by norm_num))
  intro x hx
  have hx1 : 1 < x := lt_trans (by norm_num : (1 : ℝ) < 2) hx
  exact div_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (Real.log_pos hx1).le _))
    (zero_lt_one.trans hx1).le

/-- The endpoint error in the integral test is negligible relative to the
explicit tail. -/
theorem logPower_density_div_tail_tendsto (β : ℝ) :
    Tendsto (fun x : ℝ => (β * (Real.log x) ^ (-1 - β) / x) /
      (Real.log x) ^ (-β)) atTop (𝓝 0) := by
  have hlim := ((tendsto_const_nhds (x := β)).div_atTop
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).mul
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  simp only [zero_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hl := Real.log_pos hx
  have hp := Real.rpow_pos_of_pos hl (-β)
  rw [show -1 - β = -β - 1 by ring, Real.rpow_sub hl, Real.rpow_one]
  simp only [Function.comp_def, id_eq]
  field_simp [hp.ne', hl.ne', (zero_lt_one.trans hx).ne']

/-- The reference coefficient tail sum has the explicit equivalent needed by
Example 1. This is an analytic series, rather than an offspring-law assertion. -/
theorem logPower_tail_sum_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N : ℕ =>
      (∑' j : ℕ, β * (Real.log ((j + N : ℕ) : ℝ)) ^ (-1 - β) /
        ((j + N : ℕ) : ℝ)) / (Real.log (N : ℝ)) ^ (-β)) atTop (𝓝 1) := by
  let d : ℝ → ℝ := fun x => β * (Real.log x) ^ (-1 - β) / x
  have hs : Summable (fun n : ℕ => d n) := summable_logPower_tail hβ
  have herr : Tendsto (fun N : ℕ => d N / (Real.log (N : ℝ)) ^ (-β))
      atTop (𝓝 0) := (logPower_density_div_tail_tendsto β).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ => 1 + d N / (Real.log (N : ℝ)) ^ (-β))
      atTop (𝓝 1) := by simpa only [add_zero] using herr.const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hp := Real.rpow_pos_of_pos (Real.log_pos hN1) (-β)
    apply (le_div_iff₀ hp).mpr
    rw [one_mul, ← integral_Ioi_logPower_tail hβ hN1]
    apply AntitoneOn.integral_le_tsum_comp_add N
      (antitoneOn_logPower_tail hβ hN1) hs
    intro x hx
    exact div_nonneg (mul_nonneg hβ.le
      (Real.rpow_nonneg (Real.log_pos (hN1.trans hx)).le _))
      (zero_lt_one.trans (hN1.trans hx)).le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hp := Real.rpow_pos_of_pos (Real.log_pos hN1) (-β)
    have hbound := AntitoneOn.tsum_comp_add_le_integral N
      (antitoneOn_logPower_tail hβ hN1) (integrableOn_logPower_tail hβ hN1)
      (fun x hx => div_nonneg (mul_nonneg hβ.le
        (Real.rpow_nonneg (Real.log_pos (hN1.trans hx)).le _))
        (zero_lt_one.trans (hN1.trans hx)).le)
    rw [integral_Ioi_logPower_tail hβ hN1] at hbound
    have hsN : Summable (fun j : ℕ => d (j + N : ℕ)) := (summable_nat_add_iff N).2 hs
    have hsum : (∑' j : ℕ, d (j + N : ℕ)) ≤ d N + (Real.log (N : ℝ)) ^ (-β) := by
      rw [hsN.tsum_eq_zero_add]
      simp only [zero_add]
      apply add_le_add_right
      simpa only [d, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound
    calc
      _ ≤ (d N + (Real.log (N : ℝ)) ^ (-β)) / (Real.log (N : ℝ)) ^ (-β) :=
        div_le_div_of_nonneg_right hsum hp.le
      _ = _ := by rw [add_div, div_self hp.ne', add_comm]

/-- The same tail equivalent for every summable perturbation of the explicit
density. This supplies the analytic stability step for coefficient asymptotics. -/
theorem logPower_tail_sum_of_ratio {β : ℝ} (hβ : 0 < β) {u : ℕ → ℝ}
    (hu : Summable u)
    (huv : Tendsto (fun n : ℕ => u n /
      (β * (Real.log (n : ℝ)) ^ (-1 - β) / (n : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑' j : ℕ, u (j + N)) / (Real.log (N : ℝ)) ^ (-β))
      atTop (𝓝 1) := by
  let v : ℕ → ℝ := fun n => β * (Real.log (n : ℝ)) ^ (-1 - β) / (n : ℝ)
  have hv : Summable v := summable_logPower_tail hβ
  have hvpos : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact div_pos (mul_pos hβ (Real.rpow_pos_of_pos (Real.log_pos hn1) _))
      (zero_lt_one.trans hn1)
  have hratio := summable_tail_ratio_tendsto_one hu hv hvpos huv
  have hmain := hratio.mul (logPower_tail_sum_tendsto hβ)
  simp only [one_mul] at hmain
  apply hmain.congr'
  obtain ⟨M, hM⟩ := eventually_atTop.mp hvpos
  filter_upwards [eventually_ge_atTop M] with N hN
  have hvN : Summable (fun j => v (j + N)) := (summable_nat_add_iff N).2 hv
  have hp : 0 < ∑' j : ℕ, v (j + N) :=
    hvN.tsum_pos (fun j => (hM (j + N) (by omega)).le) 0 (hM (0 + N) (by omega))
  change ((∑' j : ℕ, u (j + N)) / (∑' j : ℕ, v (j + N))) *
    ((∑' j : ℕ, v (j + N)) / (Real.log (N : ℝ)) ^ (-β)) = _
  rw [div_mul_div_cancel₀ hp.ne']

end CriticalTrees.Cauchy
