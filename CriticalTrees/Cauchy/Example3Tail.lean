module

public import CriticalTrees.Cauchy.Example3Analysis
public import CriticalTrees.Cauchy.ExamplesTailComparison

/-! # Integral and series tails for the stretched exponential coefficient -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem example3_tail_integral_tendsto {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun x : ℝ => (∫ t in Set.Ioi x, example3Coefficient β t / t) /
      example3Residual β x) atTop (𝓝 1) := by
  have hh := (stretchedExponential_tail_integral_tendsto hβ hβ1).comp Real.tendsto_log_atTop
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have he : (fun t : ℝ => example3Coefficient β t / t) =
      (fun t : ℝ => t⁻¹ • (((1 - β) / β) * ((Real.log t) ^ (-β) * Real.exp (-(Real.log t) ^ β)))) := by
    funext t
    simp only [example3Coefficient, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [he, integral_comp_log_Ioi
    (fun u : ℝ => ((1 - β) / β) * (u ^ (-β) * Real.exp (-u ^ β)))
    (zero_lt_one.trans hx), integral_const_mul]
  simp only [example3Residual, Function.comp_def]
  field_simp [hβ.ne', (sub_pos.mpr hβ1).ne']

theorem example3_density_div_residual_tendsto {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun x : ℝ => (example3Coefficient β x / x) / example3Residual β x)
      atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => (Real.log x) ^ (β - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp Real.tendsto_log_atTop
  have hh := (hp.const_mul β).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hu := Real.log_pos hx
  simp only [id_eq]
  rw [show β - 1 = -β - (1 - 2 * β) by ring, Real.rpow_sub hu]
  unfold example3Coefficient example3Residual
  field_simp [(Real.exp_pos (-(Real.log x) ^ β)).ne',
    (Real.rpow_pos_of_pos hu (1 - 2 * β)).ne', hβ.ne', (sub_pos.mpr hβ1).ne']

theorem example3_tail_sum_tendsto {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun N : ℕ => (∑' j : ℕ, example3Coefficient β (j + N : ℕ) / (j + N : ℕ)) /
      example3Residual β N) atTop (𝓝 1) := by
  let d : ℝ → ℝ := fun x => example3Coefficient β x / x
  have hs : Summable (fun n : ℕ => d n) := summable_example3Density hβ hβ1
  have hI := (example3_tail_integral_tendsto hβ hβ1).comp tendsto_natCast_atTop_atTop
  have herr := (example3_density_div_residual_tendsto hβ hβ1).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ =>
      (∫ t in Set.Ioi (N : ℝ), d t) / example3Residual β N + d N / example3Residual β N)
      atTop (𝓝 1) := by simpa only [Function.comp_def, add_zero] using hI.add herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hI hu
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    apply div_le_div_of_nonneg_right _ (example3Residual_pos hβ hβ1 hN1).le
    apply AntitoneOn.integral_le_tsum_comp_add N
      (antitoneOn_example3Density hβ hβ1 hN1) hs
    intro x hx
    exact (div_pos (example3Coefficient_pos hβ hβ1 (hN1.trans hx))
      (zero_lt_one.trans (hN1.trans hx))).le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hb := AntitoneOn.tsum_comp_add_le_integral N
      (antitoneOn_example3Density hβ hβ1 hN1) (integrableOn_example3Density hβ hβ1 hN1)
      (fun x hx => (div_pos (example3Coefficient_pos hβ hβ1 (hN1.trans hx))
        (zero_lt_one.trans (hN1.trans hx))).le)
    have hsN : Summable (fun j : ℕ => d (j + N : ℕ)) := (summable_nat_add_iff N).2 hs
    have hb' : (∑' j : ℕ, d (j + N : ℕ)) ≤ d N + ∫ t in Set.Ioi (N : ℝ), d t := by
      rw [hsN.tsum_eq_zero_add]
      simp only [zero_add]
      apply add_le_add_right
      simpa only [d, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb
    rw [← add_div, add_comm]
    exact div_le_div_of_nonneg_right hb' (example3Residual_pos hβ hβ1 hN1).le

theorem example3_tail_sum_of_ratio {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    {u : ℕ → ℝ} (hu : Summable u)
    (hr : Tendsto (fun n : ℕ => u n / (example3Coefficient β n / (n : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑' j : ℕ, u (j + N)) / example3Residual β N) atTop (𝓝 1) := by
  let v : ℕ → ℝ := fun n => example3Coefficient β n / (n : ℝ)
  have hv : Summable v := summable_example3Density hβ hβ1
  have hvpos : ∀ᶠ n : ℕ in atTop, 0 < v n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact div_pos (example3Coefficient_pos hβ hβ1 hn1) (zero_lt_one.trans hn1)
  have hh := (summable_tail_ratio_tendsto_one hu hv hvpos hr).mul (example3_tail_sum_tendsto hβ hβ1)
  simp only [one_mul] at hh
  apply hh.congr'
  obtain ⟨M, hM⟩ := eventually_atTop.mp hvpos
  filter_upwards [eventually_ge_atTop M] with N hN
  have hvN : Summable (fun j : ℕ => v (j + N)) := (summable_nat_add_iff N).2 hv
  have hp : 0 < ∑' j : ℕ, v (j + N) :=
    hvN.tsum_pos (fun j => (hM (j + N) (by omega)).le) 0 (hM (0 + N) (by omega))
  exact div_mul_div_cancel₀ hp.ne'

end CriticalTrees.Cauchy
