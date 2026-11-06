module

public import CriticalTrees.Cauchy.TailMeanBasics
public import CriticalTrees.Probability.FloorRealIntegral
public import CriticalTrees.Cauchy.TailKernelIntegral
import Mathlib.Tactic

/-! # Genuine weighted floor integrals for the critical offspring first moment

Criticality supplies finite total mass for the ENNReal weighted steps and thus
actual real integrability, including after the normalized positive dilation.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

/-- The weighted floor function has finite real integral on the whole
nonnegative half-line, directly from the critical first-moment sum. -/
theorem integrableOn_nat_floor_firstMoment (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    IntegrableOn (fun x : ℝ => (Nat.floor x : ℝ) * (μ (Nat.floor x)).toReal)
      (Set.Ici 0) volume := by
  let B : ℕ → ℝ≥0∞ := fun k => (k : ℝ≥0∞) * μ k
  have hmeas : Measurable (fun x : ℝ => B (Nat.floor x)) :=
    (measurable_of_countable B).comp Nat.measurable_floor
  have hlin : (∫⁻ x in Set.Ici (0 : ℝ), B (Nat.floor x) ∂volume) = 1 := by
    rw [Probability.lintegral_nat_floor]
    exact hm
  have hi : Integrable (fun x : ℝ => (B (Nat.floor x)).toReal)
      (volume.restrict (Set.Ici 0)) :=
    integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable (by rw [hlin]; exact ENNReal.one_ne_top)
  simpa only [IntegrableOn, B, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hi

/-- Every nonnegative real cutoff inherits actual integrability. -/
theorem integrableOn_nat_floor_firstMoment_Ici (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ => (Nat.floor x : ℝ) * (μ (Nat.floor x)).toReal)
      (Set.Ici a) volume :=
  (integrableOn_nat_floor_firstMoment μ hm).mono_set (fun _ hx => ha.trans hx)

/-- The actual weighted floor integral at an integer cutoff is precisely the
actual truncated first offspring expectation. -/
theorem integral_nat_floor_firstMoment_tail (μ : PMF ℕ) (hm : Law.IsCritical μ) (n : ℕ) :
    (∫ x in Set.Ici (n : ℝ), (Nat.floor x : ℝ) * (μ (Nat.floor x)).toReal ∂volume) =
      tailFirstMoment μ n := by
  classical
  let B : ℕ → ℝ≥0∞ := fun k => (k : ℝ≥0∞) * μ k
  have hB (k : ℕ) : B k ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (μ.apply_ne_top k)
  have hfinite (k : ℕ) : (if n ≤ k then B k else 0) ≠ ∞ := by
    split_ifs
    · exact hB k
    · exact ENNReal.zero_ne_top
  have hr : (∑' k : ℕ, if n ≤ k then B k else 0).toReal = tailFirstMoment μ n := by
    rw [ENNReal.tsum_toReal_eq hfinite, tailFirstMoment_eq_tsum μ hm (n : ℝ)]
    apply tsum_congr
    intro k
    simp only [Nat.cast_le]
    split_ifs <;> simp [B, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hraw := Probability.integral_nat_floor_toReal_tail B hB n
  simpa only [B, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hraw.trans hr

private theorem scaled_firstMoment_kernel_eq (μ : PMF ℕ) (n : ℕ) (hn : 1 ≤ n)
    (z t : ℝ) :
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

/-- The actual normalized first-moment kernel is integrable on the entire
positive tail, even for a zero normalizing denominator. -/
theorem integrable_scaled_nat_floor_firstMoment_tail (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    IntegrableOn (fun t : ℝ => ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
      ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / z)) (Set.Ioi 1) volume := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  let g : ℝ → ℝ := fun x => (Nat.floor x : ℝ) * (μ (Nat.floor x)).toReal
  have hgi : IntegrableOn g (Set.Ioi (n : ℝ)) volume :=
    (integrableOn_nat_floor_firstMoment_Ici μ hm (Nat.cast_nonneg n)).mono_set (fun _ hx => hx.le)
  have hcomp : IntegrableOn (fun t : ℝ => g (t * (n : ℝ))) (Set.Ioi 1) volume := by
    apply (integrableOn_Ioi_comp_mul_right_iff g 1 hnpos).mpr
    simpa only [one_mul] using hgi
  exact (hcomp.const_mul ((n : ℝ) / z)).congr
    (Eventually.of_forall fun t => (scaled_firstMoment_kernel_eq μ n hn z t).symm)

/-- Normalized weighted integration gives the exact actual tail mean divided
by the normalizing scalar, with no additional integrability assumption. -/
theorem integral_scaled_nat_floor_firstMoment_tail (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    (∫ t in Set.Ioi (1 : ℝ), ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
      ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / z) ∂volume) =
        tailFirstMoment μ n / z := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  simp_rw [scaled_firstMoment_kernel_eq μ n hn z]
  rw [integral_const_mul,
    integral_comp_mul_right_Ioi (fun x => (Nat.floor x : ℝ) * (μ (Nat.floor x)).toReal) 1 hnpos]
  simp only [one_mul, smul_eq_mul]
  rw [← integral_Ici_eq_integral_Ioi, integral_nat_floor_firstMoment_tail μ hm n]
  simp only [div_eq_mul_inv]
  calc
    ((n : ℝ) * z⁻¹) * ((n : ℝ)⁻¹ * tailFirstMoment μ n) =
        ((n : ℝ) * (n : ℝ)⁻¹) * (tailFirstMoment μ n * z⁻¹) := by ring
    _ = tailFirstMoment μ n * z⁻¹ := by rw [mul_inv_cancel₀ hnpos.ne', one_mul]

end CriticalTrees.Cauchy
