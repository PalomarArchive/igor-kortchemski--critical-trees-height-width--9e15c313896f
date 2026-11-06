module

public import CriticalTrees.Cauchy.TailScale
public import CriticalTrees.Cauchy.ScaleRegularity
public import CriticalTrees.Cauchy.ScaleLimits
public import CriticalTrees.Probability.IntegralRatio
import Mathlib.Tactic

/-! # Comparison of the residual and tail-expectation height scales -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The PGF residual scale and the actual tail-expectation scale are
asymptotically equivalent. -/
theorem scaleIntegral_div_tailScaleIntegral_tendsto_one (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Tendsto (fun y : ℝ => scaleIntegral μ y / tailScaleIntegral μ y) atTop (𝓝 1) := by
  have hscale : Tendsto (fun x : ℝ =>
      (1 / (x * ellStar μ x)) / (1 / (x * tailFirstMoment μ x))) atTop (𝓝 1) := by
    have htail : Tendsto (fun x : ℝ => tailFirstMoment μ x / ellStar μ x) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using
        (ellStar_div_tailFirstMoment_tendsto_one μ hμ).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    apply htail.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hT := hμ.tailFirstMoment_pos x
    have hell := ellStar_pos μ hμ.1 hμ.nonunary hx
    field_simp [hxpos.ne', hT.ne', hell.ne']
  unfold scaleIntegral tailScaleIntegral
  exact Probability.intervalIntegral_div_intervalIntegral_tendsto_one
    (fun _ hy => intervalIntegrable_scaleIntegrand μ hμ.1 hμ.nonunary hy)
    (fun _ hy => intervalIntegrable_tailScaleIntegrand μ hμ hy)
    (fun x hx => one_div_pos.mpr (mul_pos (zero_lt_one.trans_le hx) (hμ.tailFirstMoment_pos x)))
    (tailScaleIntegral_slowlyVarying_and_tendsto μ hμ).2 hscale

/-- The PGF residual scale is slowly varying, by asymptotic equivalence with
the eventually positive tail-expectation scale. -/
theorem scaleIntegral_slowlyVarying (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    StableTrees.SlowlyVarying (scaleIntegral μ) := by
  have hWatTop := (tailScaleIntegral_slowlyVarying_and_tendsto μ hμ).2
  exact Probability.slowlyVarying_of_ratio_tendsto_one_of_eventually_pos
    (hWatTop.eventually (eventually_gt_atTop 0))
    (tailScaleIntegral_slowlyVarying_and_tendsto μ hμ).1
    (scaleIntegral_div_tailScaleIntegral_tendsto_one μ hμ)

/-- The residual scale is strictly increasing on its integration domain. -/
theorem strictMonoOn_scaleIntegral (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    StrictMonoOn (scaleIntegral μ) (Set.Ici 1) := by
  intro a ha b hb hab
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x * ellStar μ x)) (Set.Icc a b) :=
    (continuousOn_scaleIntegrand μ hm hne).mono fun x hx => ha.trans hx.1
  have hpos : 0 < ∫ x in a..b, 1 / (x * ellStar μ x) := by
    apply intervalIntegral.integral_pos hab hcont
    · intro x hx
      exact (one_div_pos.mpr (mul_pos (zero_lt_one.trans_le (ha.trans hx.1.le))
        (ellStar_pos μ hm hne (ha.trans hx.1.le)))).le
    · exact ⟨a, ⟨le_rfl, hab.le⟩,
        one_div_pos.mpr (mul_pos (zero_lt_one.trans_le ha) (ellStar_pos μ hm hne ha))⟩
  have hi : IntervalIntegrable (fun x : ℝ => 1 / (x * ellStar μ x)) volume a b := by
    apply (intervalIntegrable_scaleIntegrand μ hm hne hb).mono_set
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (ha.trans hab.le)]
    exact Set.Icc_subset_Icc ha le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_scaleIntegrand μ hm hne ha) hi
  unfold scaleIntegral
  linarith

/-- The residual scale is continuous on its integration domain. -/
theorem continuousOn_scaleIntegral (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ContinuousOn (scaleIntegral μ) (Set.Ici 1) := by
  intro x hx
  change 1 ≤ x at hx
  have hx1 : (1 : ℝ) ≤ x + 1 := by linarith
  have hi := intervalIntegrable_scaleIntegrand μ hm hne hx1
  have hbase : (1 : ℝ) ∈ Set.uIcc (1 : ℝ) (x + 1) := by
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ x + 1)]
    exact ⟨le_rfl, hx1⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' hi hbase
  change ContinuousWithinAt (fun y : ℝ => ∫ t in (1 : ℝ)..y, 1 / (t * ellStar μ t))
    (Set.Ici 1) x
  apply (hc x (by
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ x + 1)]
    exact ⟨hx, by linarith⟩)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : x < x + 1))] with y hy hyx
  rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ x + 1)]
  exact ⟨hy, hyx.le⟩

/-- The tail-expectation scale is monotone on its integration domain. -/
theorem monotoneOn_tailScaleIntegral (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    MonotoneOn (tailScaleIntegral μ) (Set.Ici 1) := by
  intro a ha b hb hab
  have hi : IntervalIntegrable (fun x : ℝ => 1 / (x * tailFirstMoment μ x)) volume a b := by
    apply (intervalIntegrable_tailScaleIntegrand μ hμ hb).mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]
    exact Set.Icc_subset_Icc ha le_rfl
  have hnonneg : 0 ≤ ∫ x in a..b, 1 / (x * tailFirstMoment μ x) := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    exact (one_div_pos.mpr (mul_pos (zero_lt_one.trans_le (ha.trans hx.1))
      (hμ.tailFirstMoment_pos x))).le
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tailScaleIntegrand μ hμ ha) hi
  unfold tailScaleIntegral
  linarith

/-- Source line 788: the residual scale grows faster than the reciprocal
residual itself. -/
theorem ellStar_mul_scaleIntegral_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Tendsto (fun y : ℝ => ellStar μ y * scaleIntegral μ y) atTop atTop := by
  have hratio := ellStar_div_tailFirstMoment_tendsto_one μ hμ
  have hTW := tailFirstMoment_mul_tailScaleIntegral_tendsto_atTop μ hμ
  have hVW := scaleIntegral_div_tailScaleIntegral_tendsto_one μ hμ
  have hprod := (hratio.pos_mul_atTop zero_lt_one hTW).atTop_mul_pos zero_lt_one hVW
  apply hprod.congr'
  have hW := (tailScaleIntegral_slowlyVarying_and_tendsto μ hμ).2
  filter_upwards [hW.eventually (eventually_gt_atTop 0)] with y hy
  have hT := hμ.tailFirstMoment_pos y
  field_simp

end CriticalTrees.Cauchy
