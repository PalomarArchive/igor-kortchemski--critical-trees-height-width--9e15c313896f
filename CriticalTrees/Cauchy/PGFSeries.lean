module

public import CriticalTrees.Cauchy.TailCoefficients
public import CriticalTrees.Probability.PowerPrefix
import Mathlib.Tactic

/-! # The real generating function and its summable tail expansion -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

theorem summable_real_atoms (μ : PMF ℕ) : Summable (fun j => (μ j).toReal) :=
  ENNReal.summable_toReal μ.tsum_coe_ne_top

theorem tsum_real_atoms (μ : PMF ℕ) : (∑' j : ℕ, (μ j).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]

theorem pgf_eq_tsum (μ : PMF ℕ) {t : ℝ} (ht : 0 ≤ t) :
    pgf μ t = ∑' j : ℕ, (μ j).toReal * t ^ j := by
  unfold pgf offspringGF
  rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht]
  apply tsum_congr
  intro j
  rw [μ.toMeasure_apply_singleton j (measurableSet_singleton j)]

theorem summable_tail_powers (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {t : ℝ} (ht : 0 ≤ t) (htone : t ≤ 1) :
    Summable (fun k => tailCoefficient μ k * t ^ (k + 1)) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (tailCoefficient_nonneg μ k) (pow_nonneg ht _))
    (fun k => ?_) (summable_tailCoefficient μ hm)
  exact mul_le_of_le_one_right (tailCoefficient_nonneg μ k) (pow_le_one₀ ht htone)

theorem summable_atom_power_prefix (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {t : ℝ} (ht : 0 ≤ t) (htone : t ≤ 1) :
    Summable (fun j => (μ j).toReal * ∑ k ∈ Finset.range (j - 1), t ^ (k + 1)) := by
  have hs : Summable (fun j : ℕ => ((j - 1 : ℕ) : ℝ) * (μ j).toReal) := by
    have h := ENNReal.summable_toReal (by rw [Law.critical_excess_identity hm]; exact μ.apply_ne_top 0)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => pow_nonneg ht _)) (fun j => ?_) hs
  have hp : (∑ k ∈ Finset.range (j - 1), t ^ (k + 1)) ≤ ((j - 1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (j - 1), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => pow_le_one₀ ht htone
      _ = _ := by simp
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp (ENNReal.toReal_nonneg (a := μ j))

theorem pgf_eq_tail_powers (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {t : ℝ} (ht : 0 ≤ t) (htone : t ≤ 1) :
    pgf μ t = t + (1 - t) * ((μ 0).toReal -
      ∑' k : ℕ, tailCoefficient μ k * t ^ (k + 1)) := by
  have hs := summable_real_atoms μ
  have hb : Summable (fun j : ℕ => (μ j).toReal * (if j = 0 then 1 else t)) := by
    apply Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hs
    · split_ifs <;> positivity
    · by_cases hj : j = 0
      · simp [hj]
      · simp only [hj, ite_false]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg htone
  have hrest : (∑' j : ℕ, (μ (j + 1)).toReal) = 1 - (μ 0).toReal := by
    have h := hs.tsum_eq_zero_add
    rw [tsum_real_atoms μ] at h
    linarith
  have hbase : (∑' j : ℕ, (μ j).toReal * (if j = 0 then 1 else t)) =
      (μ 0).toReal + t * (1 - (μ 0).toReal) := by
    rw [hb.tsum_eq_zero_add]
    simp only [ite_true, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [tsum_mul_right, hrest]
    ring
  have hterm (j : ℕ) : (μ j).toReal * t ^ j =
      (μ j).toReal * (if j = 0 then 1 else t) -
        (1 - t) * ((μ j).toReal * ∑ k ∈ Finset.range (j - 1), t ^ (k + 1)) := by
    rw [Probability.power_eq_base_sub_prefix t j]
    ring
  rw [pgf_eq_tsum μ ht]
  simp_rw [hterm]
  rw [hb.tsum_sub ((summable_atom_power_prefix μ hm ht htone).mul_left (1 - t)),
    tsum_mul_left, hbase, ← weighted_tailCoefficient_sum μ (fun k => t ^ (k + 1)) (fun _ => pow_nonneg ht _)]
  ring

end CriticalTrees.Cauchy
