module

public import CriticalTrees.Cauchy.ScalarLimitHistogram
public import CriticalTrees.Cauchy.ScalarLimitFloor
public import CriticalTrees.Cauchy.ScalarLimitDefinitions
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-! # Dominated convergence for the positive compensated scalar histogram -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

noncomputable def highScalarHistogram (μ : PMF ℕ) (a : ℕ → ℝ)
    (M n : ℕ) (lam x : ℝ) : ℝ :=
  if M ≤ ⌊x * a n⌋₊ + 1 then
    (n : ℝ) * a n * (μ (⌊x * a n⌋₊ + 1)).toReal *
      scalarCompensator lam ((⌊x * a n⌋₊ : ℝ) / a n) else 0

private noncomputable def scalarHistogramEnvelope (C lam x : ℝ) : ℝ :=
  if x ≤ 1 then 2 * C * lam ^ 2 * x ^ (-1 / 2 : ℝ)
  else 2 * C * (1 + lam) * x ^ (-3 / 2 : ℝ)

private theorem integrable_scalarHistogramEnvelope (C lam : ℝ) :
    IntegrableOn (scalarHistogramEnvelope C lam) (Ioi 0) := by
  have hlo0 : IntegrableOn (fun x : ℝ => 2 * C * lam ^ 2 * x ^ (-1 / 2 : ℝ))
      (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
      (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _
  have hlo : IntegrableOn (scalarHistogramEnvelope C lam) (Ioc 0 1) := by
    apply hlo0.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [scalarHistogramEnvelope, ite_eq_left hx.2]
  have hhi0 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
    zero_lt_one).const_mul (2 * C * (1 + lam))
  have hhi : IntegrableOn (scalarHistogramEnvelope C lam) (Ioi 1) := by
    apply hhi0.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [scalarHistogramEnvelope, ite_eq_right (not_le.mpr hx)]
  simpa only [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] using hlo.union hhi

private theorem scalarCompensator_continuousAt (lam : ℝ) {x : ℝ} (hx : x ≠ 1) :
    ContinuousAt (scalarCompensator lam) x := by
  by_cases hx1 : x < 1
  · apply ContinuousAt.congr (f := fun y : ℝ => Real.exp (-lam * y) - 1 + lam * y)
    · fun_prop
    · filter_upwards [eventually_lt_nhds hx1] with y hy
      simp [scalarCompensator, hy.le]
  · have hxgt : 1 < x := lt_of_le_of_ne (le_of_not_gt hx1) hx.symm
    apply ContinuousAt.congr (f := fun y : ℝ => Real.exp (-lam * y) - 1)
    · fun_prop
    · filter_upwards [eventually_gt_nhds hxgt] with y hy
      simp [scalarCompensator, not_le.mpr hy]

private theorem highScalarHistogram_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) (M : ℕ) (lam : ℝ)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    Tendsto (fun n => highScalarHistogram μ a M n lam x) atTop
      (𝓝 (cauchyLaplaceKernel lam x)) := by
  have hat := ha.tendsto_atTop hμ
  have hfloor := (tendsto_nat_floor_mul_div_atTop hx.le).comp hat
  have hq := (scalarCompensator_continuousAt lam hx1).tendsto.comp hfloor
  have hh := (scalar_rescaled_mass_tendsto μ hμ ha hx).mul hq
  have hkt : Tendsto (fun n : ℕ => ⌊x * a n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hat.const_mul_atTop hx)
  have heq : cauchyLaplaceKernel lam x = x⁻¹ ^ 2 * scalarCompensator lam x := by
    unfold cauchyLaplaceKernel scalarCompensator
    ring
  rw [heq]
  apply hh.congr'
  filter_upwards [hkt.eventually_ge_atTop M] with n hn
  simp only [highScalarHistogram, ite_eq_left (show M ≤ ⌊x * a n⌋₊ + 1 by omega), Function.comp_def]

private theorem highScalarHistogram_bound {μ : PMF ℕ} {a : ℕ → ℝ}
    {M n : ℕ} {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 ≤ lam) (han : 0 < a n)
    (hmass : ∀ x : ℝ, 0 < x → M ≤ ⌊x * a n⌋₊ + 1 →
      (n : ℝ) * a n * (μ (⌊x * a n⌋₊ + 1)).toReal ≤
        C * (x ^ (-3 / 2 : ℝ) + x ^ (-5 / 2 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    ‖highScalarHistogram μ a M n lam x‖ ≤ scalarHistogramEnvelope C lam x := by
  have henv : 0 ≤ scalarHistogramEnvelope C lam x := by
    unfold scalarHistogramEnvelope
    split_ifs <;> positivity
  unfold highScalarHistogram
  split_ifs with hk
  · rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * a n * (μ (⌊x * a n⌋₊ + 1)).toReal)]
    have hy0 : 0 ≤ (⌊x * a n⌋₊ : ℝ) / a n := by positivity
    have hyx : (⌊x * a n⌋₊ : ℝ) / a n ≤ x := by
      apply (div_le_iff₀ han).2
      simpa only [mul_comm] using Nat.floor_le (mul_nonneg hx.le han.le)
    have hm := hmass x hx hk
    by_cases hx1 : x ≤ 1
    · have hq := scalarCompensator_bound_small hlam hy0 (hyx.trans hx1)
      have hq' : |scalarCompensator lam ((⌊x * a n⌋₊ : ℝ) / a n)| ≤ lam ^ 2 * x ^ 2 := by
        apply hq.trans
        gcongr
      have hpow : x ^ (1 / 2 : ℝ) ≤ x ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num)
      calc
        _ ≤ (C * (x ^ (-3 / 2 : ℝ) + x ^ (-5 / 2 : ℝ))) * (lam ^ 2 * x ^ 2) :=
          mul_le_mul hm hq' (abs_nonneg _) (by positivity)
        _ = C * lam ^ 2 * (x ^ (1 / 2 : ℝ) + x ^ (-1 / 2 : ℝ)) := by
          have h1 : x ^ (-3 / 2 : ℝ) * x ^ 2 = x ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_two, ← Real.rpow_add hx]; norm_num
          have h2 : x ^ (-5 / 2 : ℝ) * x ^ 2 = x ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_two, ← Real.rpow_add hx]; norm_num
          calc
            _ = C * lam ^ 2 * (x ^ (-3 / 2 : ℝ) * x ^ 2 +
                x ^ (-5 / 2 : ℝ) * x ^ 2) := by ring
            _ = _ := by rw [h1, h2]
        _ ≤ scalarHistogramEnvelope C lam x := by
          rw [scalarHistogramEnvelope, ite_eq_left hx1]
          nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hC (sq_nonneg lam))]
    · have hq := scalarCompensator_bound hlam hy0
      have hxge : 1 ≤ x := le_of_not_ge hx1
      have hpow : x ^ (-5 / 2 : ℝ) ≤ x ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hxge (by norm_num)
      calc
        _ ≤ (C * (x ^ (-3 / 2 : ℝ) + x ^ (-5 / 2 : ℝ))) * (1 + lam) :=
          mul_le_mul hm hq (abs_nonneg _) (by positivity)
        _ ≤ scalarHistogramEnvelope C lam x := by
          rw [scalarHistogramEnvelope, ite_eq_right hx1]
          nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hC (by linarith : 0 ≤ 1 + lam))]
  · simpa only [norm_zero] using henv

/-- Dominated convergence after removal of a fixed finite initial block. -/
theorem exists_highScalarHistogram_integral_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) :
    ∃ M : ℕ, 2 ≤ M ∧
      Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ), highScalarHistogram μ a M n lam x)
        atTop (𝓝 (lam * Real.log lam + (Real.eulerMascheroniConstant - 1) * lam)) := by
  obtain ⟨C, hC, M, hM, hb⟩ := exists_scalar_histogram_bound μ hμ ha
  refine ⟨M, hM, ?_⟩
  rw [← integral_cauchyLaplaceKernel hlam]
  apply tendsto_integral_filter_of_dominated_convergence (scalarHistogramEnvelope C lam)
  · apply Eventually.of_forall
    intro n
    have hm : Measurable (highScalarHistogram μ a M n lam) := by
      exact (measurable_of_countable (fun k : ℕ => if M ≤ k + 1 then
        (n : ℝ) * a n * (μ (k + 1)).toReal * scalarCompensator lam ((k : ℝ) / a n)
        else 0)).comp (Nat.measurable_floor.comp (measurable_id.mul_const (a n)))
    exact hm.aestronglyMeasurable
  · filter_upwards [hb, (ha.tendsto_atTop hμ).eventually_gt_atTop 0] with n hn han
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact highScalarHistogram_bound hC.le hlam.le han hn hx
  · exact integrable_scalarHistogramEnvelope C lam
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (show ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), x ≠ 1 from
        (ae_restrict_of_ae (volume.ae_ne (1 : ℝ))))] with x hx hx1
    exact highScalarHistogram_tendsto μ hμ ha M lam hx hx1

end CriticalTrees.Cauchy
