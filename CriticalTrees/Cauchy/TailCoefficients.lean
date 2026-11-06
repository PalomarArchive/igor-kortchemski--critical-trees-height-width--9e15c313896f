module

public import CriticalTrees.Cauchy.SurvivalDefinitions
public import CriticalTrees.Law.CriticalTruncation
public import CriticalTrees.Probability.NatTailSum
import Mathlib.Tactic

/-! # Summable coefficients of the critical generating-function residual -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

theorem tail_mass_eq_tsum (μ : PMF ℕ) (k : ℕ) :
    μ.toMeasure {j : ℕ | k + 2 ≤ j} = ∑' j : ℕ, if k + 2 ≤ j then μ j else 0 := by
  rw [μ.toMeasure_apply (Set.to_countable _).measurableSet]
  apply tsum_congr
  intro j
  simp [Set.indicator]

theorem tsum_tail_mass (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    (∑' k : ℕ, μ.toMeasure {j : ℕ | k + 2 ≤ j}) = μ 0 := by
  simp_rw [tail_mass_eq_tsum]
  rw [Probability.excess_tail_sum]
  exact Law.critical_excess_identity hm

theorem summable_tailCoefficient (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    Summable (tailCoefficient μ) := by
  exact ENNReal.summable_toReal (by rw [tsum_tail_mass μ hm]; exact μ.apply_ne_top 0)

theorem tsum_tailCoefficient (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    (∑' k : ℕ, tailCoefficient μ k) = (μ 0).toReal := by
  unfold tailCoefficient
  rw [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ.toMeasure {j : ℕ | k + 2 ≤ j}),
    tsum_tail_mass μ hm]

theorem tailCoefficient_nonneg (μ : PMF ℕ) (k : ℕ) : 0 ≤ tailCoefficient μ k :=
  ENNReal.toReal_nonneg

theorem weighted_tailCoefficient_sum (μ : PMF ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    (∑' k : ℕ, tailCoefficient μ k * g k) =
      ∑' j : ℕ, (μ j).toReal * ∑ k ∈ Finset.range (j - 1), g k := by
  have h := Probability.weighted_excess_tail_sum (fun j => μ j) (fun k => ENNReal.ofReal (g k))
  simp_rw [← tail_mass_eq_tsum μ] at h
  have hreal := congrArg ENNReal.toReal h
  have hl : (∑' k : ℕ, μ.toMeasure {j : ℕ | k + 2 ≤ j} * ENNReal.ofReal (g k)).toReal =
      ∑' k : ℕ, tailCoefficient μ k * g k := by
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (measure_ne_top _ _)
      ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg _), tailCoefficient]
  have hr : (∑' j : ℕ, μ j * ∑ k ∈ Finset.range (j - 1), ENNReal.ofReal (g k)).toReal =
      ∑' j : ℕ, (μ j).toReal * ∑ k ∈ Finset.range (j - 1), g k := by
    rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (μ.apply_ne_top j)
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top))]
    apply tsum_congr
    intro j
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hg _)]
  rwa [hl, hr] at hreal

end CriticalTrees.Cauchy
