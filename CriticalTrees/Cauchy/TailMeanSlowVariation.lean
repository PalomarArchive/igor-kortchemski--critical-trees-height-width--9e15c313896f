module

public import CriticalTrees.Cauchy.TailMeanRatio
public import CriticalTrees.Probability.MonotoneSlowVariation
import Mathlib.Tactic

/-! # Slow variation of the actual offspring-tail first moment

Integer dilation differences are exact integrals of the actual weighted atom
kernel. Their band limits and the proved coefficient-to-tail limit yield the
integer ratios, and antitonicity supplies the real-argument statement.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

private theorem kernel_firstMoment_eq (μ : PMF ℕ) (n : ℕ) (hn : 1 ≤ n) (z t : ℝ) :
    ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
      ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / z) =
        ((n : ℝ) / z) *
          ((Nat.floor (t * (n : ℝ)) : ℝ) * (μ (Nat.floor (t * (n : ℝ)))).toReal) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  simp only [div_eq_mul_inv, pow_two]
  calc
    _ = ((n : ℝ) * (n : ℝ)⁻¹) *
        (((n : ℝ) * z⁻¹) *
          ((Nat.floor (t * (n : ℝ)) : ℝ) * (μ (Nat.floor (t * (n : ℝ)))).toReal)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hnpos.ne', one_mul]

/-- The same normalized kernel with an integer lower endpoint gives the actual
first-moment tail at the dilated integer cutoff. -/
theorem integral_scaled_firstMoment_from_nat (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (z : ℝ) :
    (∫ t in Set.Ioi (m : ℝ), ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
      ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / z) ∂volume) =
        tailFirstMoment μ ((m * n : ℕ) : ℝ) / z := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  simp_rw [kernel_firstMoment_eq μ n hn z]
  rw [integral_const_mul,
    integral_comp_mul_right_Ioi (fun x => (Nat.floor x : ℝ) * (μ (Nat.floor x)).toReal)
      (m : ℝ) hnpos]
  simp only [smul_eq_mul]
  rw [← Nat.cast_mul, ← integral_Ici_eq_integral_Ioi,
    integral_nat_floor_firstMoment_tail μ hm (m * n)]
  simp only [div_eq_mul_inv]
  calc
    ((n : ℝ) * z⁻¹) * ((n : ℝ)⁻¹ * tailFirstMoment μ ((m * n : ℕ) : ℝ)) =
        ((n : ℝ) * (n : ℝ)⁻¹) * (tailFirstMoment μ ((m * n : ℕ) : ℝ) * z⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hnpos.ne', one_mul]

/-- A finite integer band is the exact difference of actual first-moment tails. -/
theorem integral_firstMoment_band_eq (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm1 : 1 ≤ m) (z : ℝ) :
    (∫ t in Set.Ioc (1 : ℝ) (m : ℝ),
      ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
        ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / z) ∂volume) =
          (tailFirstMoment μ n - tailFirstMoment μ ((m * n : ℕ) : ℝ)) / z := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi
    (integrable_scaled_nat_floor_firstMoment_tail μ hm n hn z) hmR
  rw [integral_scaled_nat_floor_firstMoment_tail μ hm n hn z,
    integral_scaled_firstMoment_from_nat μ hm n hn m z,
    intervalIntegral.integral_of_le hmR] at hsub
  rw [← hsub]
  ring

/-- The actual tail expectation is slowly varying on real arguments under the
reviewed local-Cauchy hypothesis. No monotonicity of the local mass coefficient
or regularity of the tail is assumed. -/
theorem tailFirstMoment_slowlyVarying (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    StableTrees.SlowlyVarying (tailFirstMoment μ) := by
  have hT : ∀ x : ℝ, 0 < tailFirstMoment μ x := hμ.tailFirstMoment_pos
  apply Probability.slowlyVarying_of_antitone_nat_dilations
    (antitone_tailFirstMoment μ hμ.1) hT
  intro m hm1
  obtain ⟨hm, L, hmeas, hpos, hL, hmass⟩ := hμ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hband := tail_kernel_band_tendsto_log μ L hmeas hpos hL hmass hmR
  have hdiffL : Tendsto (fun n : ℕ =>
      (tailFirstMoment μ n - tailFirstMoment μ ((m * n : ℕ) : ℝ)) / L n)
      atTop (𝓝 (Real.log (m : ℝ))) := by
    apply hband.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact integral_firstMoment_band_eq μ hm n hn m hm1 (L n)
  have hratio := coefficient_div_tailFirstMoment_tendsto_zero μ hm L hmeas hpos hL hmass
  have hproduct : Tendsto (fun n : ℕ =>
      ((tailFirstMoment μ n - tailFirstMoment μ ((m * n : ℕ) : ℝ)) / L n) *
        (L n / tailFirstMoment μ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdiffL.mul hratio
  have hdiff : Tendsto (fun n : ℕ =>
      (tailFirstMoment μ n - tailFirstMoment μ ((m * n : ℕ) : ℝ)) / tailFirstMoment μ n)
      atTop (𝓝 0) := by
    apply hproduct.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hpos] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  have htarget : Tendsto (fun n : ℕ => 1 -
      (tailFirstMoment μ n - tailFirstMoment μ ((m * n : ℕ) : ℝ)) / tailFirstMoment μ n)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
  apply htarget.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [Nat.cast_mul]
  field_simp [(hT (n : ℝ)).ne']
  ring

end CriticalTrees.Cauchy
