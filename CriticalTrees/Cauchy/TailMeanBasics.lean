module

public import CriticalTrees.Cauchy.TailMeanDefinitions
public import CriticalTrees.Law.CriticalRealMean
public import CriticalTrees.Probability.TruncatedIntegral
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-! # Basic properties of the actual truncated first offspring moment

Criticality supplies both real integrability and series summability. None of
the identities or limits relies on a totalized non-integrable expectation.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace CriticalTrees.Cauchy

/-- The real truncated first-moment series is genuinely summable at every real
threshold, including negative thresholds. -/
theorem summable_tailFirstMoment_series (μ : PMF ℕ) (hm : Law.IsCritical μ) (x : ℝ) :
    Summable (fun k : ℕ => if x ≤ (k : ℝ) then (k : ℝ) * (μ k).toReal else 0) := by
  classical
  have hfinite : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) ≠ ∞ := by
    rw [show (∑' k : ℕ, (k : ℝ≥0∞) * μ k) = 1 from hm]
    exact ENNReal.one_ne_top
  have hsum : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.summable_toReal hfinite
  apply Summable.of_nonneg_of_le _ _ hsum
  · intro k
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg
    · exact le_rfl
  · intro k
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg

/-- The actual integral equals its summable atom series. The companion
`summable_tailFirstMoment_series` rules out a totalized divergent series. -/
theorem tailFirstMoment_eq_tsum (μ : PMF ℕ) (hm : Law.IsCritical μ) (x : ℝ) :
    tailFirstMoment μ x =
      ∑' k : ℕ, if x ≤ (k : ℝ) then (k : ℝ) * (μ k).toReal else 0 := by
  classical
  rw [tailFirstMoment, μ.integral_eq_tsum _ (Law.integrable_threshold_natCast_of_critical μ hm x)]
  apply tsum_congr
  intro k
  by_cases hk : x ≤ (k : ℝ)
  · simp [hk, smul_eq_mul, mul_comm]
  · simp [hk]

theorem tailFirstMoment_nonneg (μ : PMF ℕ) (x : ℝ) : 0 ≤ tailFirstMoment μ x := by
  apply integral_nonneg
  intro k
  change 0 ≤ if x ≤ (k : ℝ) then (k : ℝ) else 0
  split_ifs
  · exact Nat.cast_nonneg k
  · exact le_rfl

/-- Moving the cutoff upwards decreases the actual integrable expectation. -/
theorem antitone_tailFirstMoment (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    Antitone (tailFirstMoment μ) := by
  intro x y hxy
  apply integral_mono (Law.integrable_threshold_natCast_of_critical μ hm y)
    (Law.integrable_threshold_natCast_of_critical μ hm x)
  intro k
  by_cases hy : y ≤ (k : ℝ)
  · simp [hy, hxy.trans hy]
  · simp only [ite_eq_right hy]
    split_ifs
    · exact Nat.cast_nonneg k
    · exact le_rfl

theorem measurable_tailFirstMoment (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    Measurable (tailFirstMoment μ) := (antitone_tailFirstMoment μ hm).measurable

/-- Integrability derived from criticality supplies the vanishing actual tail
expectation, including for the unary critical law. -/
theorem tailFirstMoment_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    Tendsto (tailFirstMoment μ) atTop (𝓝 0) :=
  Probability.tendsto_integral_upper_threshold_zero
    (measurable_of_countable (fun k : ℕ => (k : ℝ))) (Law.integrable_natCast_of_critical μ hm)

/-- Any included offspring atom contributes a lower bound on the actual tail
first moment. This does not assert positivity without a positive atom. -/
theorem natCast_mul_atom_le_tailFirstMoment (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (x : ℝ) (k : ℕ) (hk : x ≤ (k : ℝ)) :
    (k : ℝ) * (μ k).toReal ≤ tailFirstMoment μ x := by
  classical
  rw [tailFirstMoment_eq_tsum μ hm x]
  have h := (summable_tailFirstMoment_series μ hm x).sum_le_tsum {k} (fun j _ => by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg
    · exact le_rfl)
  simpa only [Finset.sum_singleton, ite_eq_left hk] using h

end CriticalTrees.Cauchy
