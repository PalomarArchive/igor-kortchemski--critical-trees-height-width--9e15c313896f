module

public import CriticalTrees.Cauchy.AbelianTailMean
public import CriticalTrees.Cauchy.ResidualRegularity
public import CriticalTrees.Probability.SlowVariationEquivalent
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # Genuine regularity of the actual PGF residual scale

Measurability is proved from the defining nonnegative countable PGF series.
Positivity and continuity give actual finite-interval integrability of the
source scale integrand, and the proved Abelian equivalent gives slow variation.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Global measurability of the actual totalized real PGF needs no moment
hypothesis or finiteness at arguments greater than one. -/
theorem measurable_pgf (μ : PMF ℕ) : Measurable (pgf μ) := by
  have hsum : Measurable (fun s : ℝ =>
      ∑' k : ℕ, μ.toMeasure {k} * (ENNReal.ofReal s)^k) :=
    Measurable.tsum fun k => measurable_const.mul (ENNReal.measurable_ofReal.pow_const k)
  exact hsum.ennreal_toReal

theorem measurable_ell (μ : PMF ℕ) : Measurable (ell μ) :=
  (((measurable_pgf μ).comp (measurable_const.sub measurable_id)).sub
    (measurable_const.sub measurable_id)).div measurable_id

theorem measurable_ellStar (μ : PMF ℕ) : Measurable (ellStar μ) :=
  (measurable_ell μ).comp (measurable_const.div measurable_id)

/-- The source scale is strictly positive on its actual integration domain. -/
theorem ellStar_pos (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) : 0 < ellStar μ x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  exact ell_pos μ hm hne (one_div_pos.mpr hxpos)
    (by simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one hx)

theorem ellStar_eventually_pos (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ∀ᶠ x : ℝ in atTop, 0 < ellStar μ x :=
  (eventually_ge_atTop (1 : ℝ)).mono fun _ hx => ellStar_pos μ hm hne hx

/-- The reciprocal map stays inside the proved residual continuity domain. -/
theorem continuousOn_ellStar (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    ContinuousOn (ellStar μ) (Set.Ici 1) := by
  have hinv : ContinuousOn (fun x : ℝ => 1 / x) (Set.Ici 1) :=
    continuousOn_const.div continuousOn_id (fun x hx => (zero_lt_one.trans_le hx).ne')
  apply (continuousOn_ell μ hm).comp hinv
  intro x hx
  exact ⟨(one_div_pos.mpr (zero_lt_one.trans_le hx)).le,
    by simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one hx⟩

theorem continuousOn_scaleIntegrand (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ContinuousOn (fun x : ℝ => 1 / (x * ellStar μ x)) (Set.Ici 1) := by
  apply continuousOn_const.div (continuousOn_id.mul (continuousOn_ellStar μ hm))
  intro x hx
  exact mul_ne_zero (zero_lt_one.trans_le hx).ne' (ellStar_pos μ hm hne hx).ne'

/-- The actual scale integral is a finite interval integral, not a totalized
value from a nonintegrable integrand. -/
theorem intervalIntegrable_scaleIntegrand (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) {y : ℝ} (hy : 1 ≤ y) :
    IntervalIntegrable (fun x : ℝ => 1 / (x * ellStar μ x)) volume 1 y :=
  ((continuousOn_scaleIntegrand μ hm hne).mono (fun _ hx => hx.1)).intervalIntegrable_of_Icc hy

/-- Source line 696: the actual PGF-defined residual scale is slowly varying,
via its proved equivalent to the actual positive offspring-tail mean. -/
theorem ellStar_slowlyVarying (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    StableTrees.SlowlyVarying (ellStar μ) :=
  Probability.slowlyVarying_of_ratio_tendsto_one hμ.tailFirstMoment_pos
    (tailFirstMoment_slowlyVarying μ hμ) (ellStar_div_tailFirstMoment_tendsto_one μ hμ)

end CriticalTrees.Cauchy
