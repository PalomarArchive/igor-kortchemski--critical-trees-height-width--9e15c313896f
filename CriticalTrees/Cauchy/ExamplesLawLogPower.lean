module

public import CriticalTrees.Cauchy.ExamplesLogPower
public import CriticalTrees.Cauchy.ScaleKeyProofs
public import CriticalTrees.Cauchy.QuantileExistence

/-! # The log-power example for the actual offspring law

The source statements passed independent review in
`docs/source-reviews/examples-early-review.md` in the coordinator checkout.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem tailFirstMoment_nat_eq_shifted_tsum (μ : PMF ℕ) (hm : Law.IsCritical μ) (N : ℕ) :
    tailFirstMoment μ N = ∑' j : ℕ, ((j + N : ℕ) : ℝ) * (μ (j + N)).toReal := by
  classical
  rw [tailFirstMoment_eq_tsum μ hm]
  have hs := (summable_tailFirstMoment_series μ hm (N : ℝ)).sum_add_tsum_nat_add N
  have hz : (∑ j ∈ Finset.range N,
      if (N : ℝ) ≤ (j : ℝ) then (j : ℝ) * (μ j).toReal else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Nat.cast_le]
    rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega)]
  rw [hz, zero_add] at hs
  rw [← hs]
  apply tsum_congr
  intro j
  rw [ite_eq_left (by exact_mod_cast (show N ≤ j + N by omega))]

theorem logPower_tailFirstMoment (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      (β * (Real.log (n : ℝ)) ^ (-1 - β))) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => tailFirstMoment μ x / (Real.log x) ^ (-β)) atTop (𝓝 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * (μ n).toReal) := by
    simpa only [show ∀ n : ℕ, (0 : ℝ) ≤ n from Nat.cast_nonneg, ite_true] using
      summable_tailFirstMoment_series μ hμ.1 0
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) * (μ n).toReal) /
      (β * (Real.log (n : ℝ)) ^ (-1 - β) / (n : ℝ))) atTop (𝓝 1) := by
    apply hcoeff.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold localMassCoefficient
    field_simp
  have hn := logPower_tail_sum_of_ratio hβ hs hr
  have hn' : Tendsto (fun N : ℕ => tailFirstMoment μ N / (Real.log (N : ℝ)) ^ (-β))
      atTop (𝓝 1) := by
    simpa only [tailFirstMoment_nat_eq_shifted_tsum μ hμ.1] using hn
  have hcTop : Tendsto (fun x : ℝ => (Nat.ceil x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop
  have hlog := log_ratio_tendsto_one hcTop tendsto_id tendsto_nat_ceil_div_atTop
  have hp := rpow_ratio_tendsto_one
    ((Real.tendsto_log_atTop.comp hcTop).eventually_gt_atTop 0)
    (Real.tendsto_log_atTop.eventually_gt_atTop 0) hlog (-β)
  have hmain := (hn'.comp tendsto_nat_ceil_atTop).mul hp
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hcTop).eventually_gt_atTop 0] with x hx hcx
  simp only [Function.comp_def] at hcx ⊢
  rw [tailFirstMoment_nat_ceil μ hμ.1]
  exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos hcx (-β)).ne'

/-- Example 1, residual scale, with the coefficient hypothesis on the actual law. -/
theorem example1_ellStar (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      (β * (Real.log (n : ℝ)) ^ (-1 - β))) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => ellStar μ x / (Real.log x) ^ (-β)) atTop (𝓝 1) := by
  have h := (ellStar_div_tailFirstMoment_tendsto_one μ hμ).mul
    (logPower_tailFirstMoment μ hμ hβ hcoeff)
  simp only [one_mul] at h
  exact h.congr' (Eventually.of_forall fun x => div_mul_div_cancel₀ (hμ.tailFirstMoment_pos x).ne')

end CriticalTrees.Cauchy
