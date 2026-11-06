module

public import CriticalTrees.Probability.FloorIntegral
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # Actual PMF tail masses as floor-step integrals

These are exact identities without criticality or regular-variation hypotheses.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

/-- The real integral of the actual atom step function is the actual tail
probability, including cutoff zero. -/
theorem integral_nat_floor_atom_tail (μ : PMF ℕ) (n : ℕ) :
    (∫ x in Set.Ici (n : ℝ), (μ (Nat.floor x)).toReal ∂volume) =
      (μ.toMeasure {j : ℕ | n ≤ j}).toReal := by
  classical
  have hmeas : Measurable (fun x : ℝ => (μ (Nat.floor x)).toReal) :=
    (measurable_of_countable (fun j : ℕ => (μ j).toReal)).comp Nat.measurable_floor
  have hlin : (∫⁻ x in Set.Ici (n : ℝ),
      ENNReal.ofReal ((μ (Nat.floor x)).toReal) ∂volume) = μ.toMeasure {j : ℕ | n ≤ j} := by
    calc
      _ = ∫⁻ x in Set.Ici (n : ℝ), μ (Nat.floor x) ∂volume := by
        apply lintegral_congr
        intro x
        exact ENNReal.ofReal_toReal (μ.apply_ne_top _)
      _ = ∑' k : ℕ, if n ≤ k then μ k else 0 := Probability.lintegral_nat_floor_tail μ n
      _ = μ.toMeasure {j : ℕ | n ≤ j} := by
        rw [μ.toMeasure_apply (Set.to_countable _).measurableSet]
        apply tsum_congr
        intro k
        simp [Set.indicator]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg) hmeas.aestronglyMeasurable,
    hlin]

/-- The normalized kernel integral is exactly the normalized actual tail.
The denominator is arbitrary, including zero under real totalized division. -/
theorem integral_scaled_nat_floor_atom_tail (μ : PMF ℕ) (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    (∫ t in Set.Ioi (1 : ℝ), (n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / z ∂volume) =
      (n : ℝ) * (μ.toMeasure {j : ℕ | n ≤ j}).toReal / z := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have hscale : (∫ t in Set.Ioi (1 : ℝ), (μ (Nat.floor (t * (n : ℝ)))).toReal ∂volume) =
      (n : ℝ)⁻¹ * (μ.toMeasure {j : ℕ | n ≤ j}).toReal := by
    rw [integral_comp_mul_right_Ioi (fun x => (μ (Nat.floor x)).toReal) 1 hnpos]
    simp only [one_mul, smul_eq_mul]
    rw [← integral_Ici_eq_integral_Ioi, integral_nat_floor_atom_tail]
  rw [integral_div, integral_const_mul, hscale]
  simp only [div_eq_mul_inv]
  calc
    (n : ℝ)^2 * ((n : ℝ)⁻¹ * (μ.toMeasure {j : ℕ | n ≤ j}).toReal) * z⁻¹ =
        ((n : ℝ) * (n : ℝ)⁻¹) *
          ((n : ℝ) * (μ.toMeasure {j : ℕ | n ≤ j}).toReal * z⁻¹) := by ring
    _ = (n : ℝ) * (μ.toMeasure {j : ℕ | n ≤ j}).toReal * z⁻¹ := by
      rw [mul_inv_cancel₀ hnpos.ne', one_mul]

end CriticalTrees.Cauchy
