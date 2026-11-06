module

public import CriticalTrees.Cauchy.TailMeanBasics
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # The area below the actual tail first moment

Fubini is applied to an integrable threshold function under the actual offspring
law and finite Lebesgue interval. This identifies the area with an actual
truncated size-weighted expectation.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace CriticalTrees.Cauchy

private theorem integral_threshold_Ioc (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (∫ t in Set.Ioc (0 : ℝ) x, if t ≤ (k : ℝ) then (k : ℝ) else 0) =
      (k : ℝ) * min x k := by
  classical
  have heq : (fun t : ℝ => if t ≤ (k : ℝ) then (k : ℝ) else 0) =
      (Set.Iic (k : ℝ)).indicator (fun _ => (k : ℝ)) := by
    funext t
    simp [Set.indicator]
  rw [heq, integral_indicator_const _ measurableSet_Iic]
  simp only [Measure.real, Measure.restrict_apply measurableSet_Iic, Set.inter_comm (Set.Iic _),
    Set.Ioc_inter_Iic, Real.volume_Ioc, sub_zero, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (le_min hx (Nat.cast_nonneg _))]
  ring

/-- Exact area formula at every nonnegative real endpoint. -/
theorem integral_tailFirstMoment_eq (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, tailFirstMoment μ t) =
      ∫ k : ℕ, (k : ℝ) * min x k ∂μ.toMeasure := by
  classical
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 x)
  have hbase : Integrable (fun p : ℝ × ℕ => (p.2 : ℝ)) (ν.prod μ.toMeasure) :=
    (Law.integrable_natCast_of_critical μ hm).comp_snd ν
  have hset : MeasurableSet {p : ℝ × ℕ | p.1 ≤ (p.2 : ℝ)} :=
    measurableSet_le measurable_fst
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp measurable_snd)
  have hF : Integrable (Function.uncurry
      (fun t : ℝ => fun k : ℕ => if t ≤ (k : ℝ) then (k : ℝ) else 0))
      (ν.prod μ.toMeasure) := by
    convert hbase.indicator hset using 1
    funext p
    simp [Function.uncurry, Set.indicator]
  rw [intervalIntegral.integral_of_le hx]
  change (∫ t, ∫ k : ℕ, (if t ≤ (k : ℝ) then (k : ℝ) else 0) ∂μ.toMeasure ∂ν) = _
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  exact Eventually.of_forall fun k => integral_threshold_Ioc x hx k

/-- The area integral is genuine: antitonicity gives local integrability. -/
theorem intervalIntegrable_tailFirstMoment (μ : PMF ℕ) (hm : Law.IsCritical μ) (a b : ℝ) :
    IntervalIntegrable (tailFirstMoment μ) volume a b :=
  (antitone_tailFirstMoment μ hm).intervalIntegrable

/-- The expectation in the area formula is genuinely integrable. -/
theorem integrable_natCast_mul_min (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (x : ℝ) (hx : 0 ≤ x) :
    Integrable (fun k : ℕ => (k : ℝ) * min x k) μ.toMeasure := by
  apply ((Law.integrable_natCast_of_critical μ hm).const_mul x).mono'
    (measurable_of_countable _).aestronglyMeasurable
  apply Eventually.of_forall
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_min hx (Nat.cast_nonneg _))) ]
  simpa only [mul_comm x (k : ℝ)] using
    mul_le_mul_of_nonneg_left (min_le_left x (k : ℝ)) (Nat.cast_nonneg k)

end CriticalTrees.Cauchy
