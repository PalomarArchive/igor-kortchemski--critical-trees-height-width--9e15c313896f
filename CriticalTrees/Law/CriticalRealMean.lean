module

public import CriticalTrees.Law.CriticalSupport
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Actual real first moments supplied by criticality

No integrability premise is added: finiteness follows from the ENNReal first
moment in `Law.IsCritical`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace CriticalTrees.Law

/-- The actual nonnegative first-moment integral is the defining critical sum. -/
theorem lintegral_natCast_eq_one_of_critical (μ : PMF ℕ) (hm : IsCritical μ) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) = 1 := by
  rw [lintegral_countable']
  simpa only [IsCritical, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hm

/-- Criticality proves real integrability, not merely a totalized integral value. -/
theorem integrable_natCast_of_critical (μ : PMF ℕ) (hm : IsCritical μ) :
    Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable
    (Eventually.of_forall fun k => Nat.cast_nonneg k)).mp
  simpa only [ENNReal.ofReal_natCast, lintegral_natCast_eq_one_of_critical μ hm] using
    (ENNReal.one_ne_top : (1 : ℝ≥0∞) ≠ ∞)

/-- The actual real expectation of the offspring number is one. -/
theorem integral_natCast_eq_one_of_critical (μ : PMF ℕ) (hm : IsCritical μ) :
    (∫ k : ℕ, (k : ℝ) ∂μ.toMeasure) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun k => Nat.cast_nonneg k)
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, lintegral_natCast_eq_one_of_critical μ hm,
    ENNReal.toReal_one]

/-- Every actual upper-threshold offspring first moment is integrable, for an
arbitrary real threshold, including negative thresholds. -/
theorem integrable_threshold_natCast_of_critical (μ : PMF ℕ) (hm : IsCritical μ) (x : ℝ) :
    Integrable (fun k : ℕ => if x ≤ (k : ℝ) then (k : ℝ) else 0) μ.toMeasure := by
  classical
  convert
    (integrable_natCast_of_critical μ hm).indicator
      (show MeasurableSet {k : ℕ | x ≤ (k : ℝ)} from (Set.to_countable _).measurableSet) using 1
  funext k
  simp [Set.indicator]

end CriticalTrees.Law
