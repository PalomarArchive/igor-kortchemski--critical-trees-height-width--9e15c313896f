module

public import CriticalTrees.Probability.SlowVariationSmallFactor
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-! # The Abelian integral mean of a positive antitone slowly varying function

A reciprocal Potter bound gives an integrable power domination on `(0,1]`.
No integral asymptotic is included among the hypotheses.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem antitone_slowlyVarying_unit_integral_tendsto_one {f : ℝ → ℝ}
    (hf : Antitone f) (hpos : ∀ x : ℝ, 0 < f x) (hL : StableTrees.SlowlyVarying f) :
    Tendsto (fun x : ℝ => ∫ t in Set.Ioc (0 : ℝ) 1, f (t * x) / f x)
      atTop (𝓝 1) := by
  obtain ⟨K, B, hK, _, hb⟩ := exists_antitone_slowlyVarying_small_factor_bound
    hf hpos hL (by norm_num : (0 : ℝ) < 1 / 2)
  have hI : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Set.Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hmeas (x : ℝ) : Measurable (fun t : ℝ => f (t * x) / f x) :=
    (hf.measurable.comp (measurable_id.mul_const x)).div_const (f x)
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ‖f (t * x) / f x‖ ≤ K * t ^ (-(1 / 2) : ℝ) := by
    filter_upwards [eventually_ge_atTop B] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (hpos _) (hpos _))]
    exact hb x hx t ht.1 ht.2
  have hlim : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      Tendsto (fun x : ℝ => f (t * x) / f x) atTop (𝓝 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hL t ht.1
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => K * t ^ (-(1 / 2) : ℝ))
    (Eventually.of_forall fun x => (hmeas x).aestronglyMeasurable) hbound
    (hI.const_mul K) hlim
  simpa using hconv

/-- The actual integral over `[0,x]` is asymptotic to `x f(x)`. -/
theorem antitone_slowlyVarying_integral_tendsto_one {f : ℝ → ℝ}
    (hf : Antitone f) (hpos : ∀ x : ℝ, 0 < f x) (hL : StableTrees.SlowlyVarying f) :
    Tendsto (fun x : ℝ => (∫ t in (0 : ℝ)..x, f t) / (x * f x)) atTop (𝓝 1) := by
  apply (antitone_slowlyVarying_unit_integral_tendsto_one hf hpos hL).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [integral_div, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right f hx.ne']
  simp only [zero_mul, one_mul, smul_eq_mul]
  field_simp

end CriticalTrees.Probability
