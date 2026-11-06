module

public import CriticalTrees.Cauchy.LocalBridgeTruncation
import Mathlib.Tactic

/-! # Chernoff control of blocks with no large increment -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- Blueprint (10), on the actual finite product of the offspring law. -/
theorem truncated_walk_chernoff (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) (m : ℕ) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | -1 ≤ ∑ i, ((ω i : ℝ) - 1) ∧ ∀ i, (ω i : ℝ) - 1 ≤ y}).toReal ≤
      Real.exp (t - (m : ℝ) * t *
        (∫ k : ℕ, (if y < (k : ℝ) - 1 then (k : ℝ) - 1 else 0) ∂μ.toMeasure) +
        (m : ℝ) * (∫ k : ℕ, (if (k : ℝ) - 1 ≤ y then ((k : ℝ) - 1) ^ 2 else 0)
          ∂μ.toMeasure) / y ^ 2 * Real.exp (t * y)) := by
  have hsubset : {ω : Fin m → ℕ | -1 ≤ ∑ i, ((ω i : ℝ) - 1) ∧
      ∀ i, (ω i : ℝ) - 1 ≤ y} ⊆ {ω | -1 ≤ ∑ i, truncatedStep y (ω i)} := by
    intro ω hω
    change -1 ≤ ∑ i, truncatedStep y (ω i)
    have heq : (∑ i, truncatedStep y (ω i)) = ∑ i, ((ω i : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact ite_eq_left (hω.2 i)
    rw [heq]
    exact hω.1
  have h := Probability.measure_sum_ge_le_exp μ.toMeasure (measurable_of_countable _)
    (integrable_truncatedStep μ hy.le) (integrable_truncatedStep_sq μ hy.le) ht hy
    (fun k => (truncatedStep_mem_Icc hy.le k).2) m (-1)
  apply ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)).trans h).trans_eq
  rw [integral_truncatedStep μ hm hy.le]
  have heq : (fun k : ℕ => truncatedStep y k ^ 2) =
      (fun k : ℕ => if (k : ℝ) - 1 ≤ y then ((k : ℝ) - 1) ^ 2 else 0) := by
    funext k
    simp only [truncatedStep]
    split_ifs <;> simp
  rw [heq]
  congr 1
  ring

/-- The numerical choice of tilt in blueprint (11). -/
theorem block_chernoff_exponent_le {b r D v m : ℝ} (hb : 8 ≤ b)
    (hr : 0 < r) (hr1 : r < 1) (hD : b / 4 ≤ m * D)
    (hv : m * v / (b / 64) ^ 2 ≤ 512 * r) :
    Real.exp (Real.log (1 / r) / (b / 64) -
      m * (Real.log (1 / r) / (b / 64)) * D +
      m * v / (b / 64) ^ 2 * Real.exp (Real.log (1 / r) / (b / 64) * (b / 64))) ≤
        Real.exp 512 * r ^ 8 := by
  have hb0 : 0 < b := by linarith
  have hy : 0 < b / 64 := by positivity
  have hl : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr).mpr hr1.le)
  have he : Real.exp (Real.log (1 / r) / (b / 64) * (b / 64)) = 1 / r := by
    rw [div_mul_cancel₀ _ hy.ne', Real.exp_log (by positivity)]
  rw [he]
  have htilt : Real.log (1 / r) / (b / 64) -
      m * (Real.log (1 / r) / (b / 64)) * D ≤ -8 * Real.log (1 / r) := by
    have hh : 1 - m * D ≤ -(b / 8) := by linarith
    have ht : 0 ≤ Real.log (1 / r) / (b / 64) := by positivity
    have hh' := mul_le_mul_of_nonneg_right hh ht
    have halg : -(b / 8) * (Real.log (1 / r) / (b / 64)) =
        -8 * Real.log (1 / r) := by field_simp; ring
    rw [halg] at hh'
    nlinarith
  have hv' := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 1 / r)
  have hvc : (512 * r) * (1 / r) = 512 := by field_simp
  rw [hvc] at hv'
  calc
    _ ≤ Real.exp (512 - 8 * Real.log (1 / r)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 512 * r ^ 8 := by
      rw [one_div, Real.log_inv]
      have heq : 512 - 8 * -Real.log r = 512 + (8 : ℕ) * Real.log r := by ring
      rw [heq, Real.exp_add, Real.exp_nat_mul, Real.exp_log hr]

end CriticalTrees.Cauchy
