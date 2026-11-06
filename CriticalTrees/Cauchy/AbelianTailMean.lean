module

public import CriticalTrees.Cauchy.ResidualAtomKernel
public import CriticalTrees.Cauchy.TailMeanArea
public import CriticalTrees.Cauchy.TailMeanSlowVariation
public import CriticalTrees.Cauchy.ScaleDefinitions
public import CriticalTrees.Probability.SlowVariationIntegral
import Mathlib.Tactic

/-! # The PGF residual is asymptotic to the actual offspring-tail first moment

The residual kernel is bounded above by the normalized area below the tail
mean, and below by arbitrarily distant tail truncations. The proved Abelian
integral mean and real slow variation close the two bounds.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem ellStar_le_tailFirstMoment_area (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {x : ℝ} (hx : 1 ≤ x) :
    ellStar μ x ≤ (∫ t in (0 : ℝ)..x, tailFirstMoment μ t) / x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hs : 0 ≤ 1 / x := (one_div_pos.mpr hxpos).le
  have hs1 : 1 / x ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hx).trans_eq (by norm_num)
  rw [ellStar, ell_eq_integral_atomResidual μ hm hs hs1,
    integral_tailFirstMoment_eq μ hm x hxpos.le, ← integral_div]
  apply integral_mono (integrable_atomResidual μ hm hs hs1)
    ((integrable_natCast_mul_min μ hm x hxpos.le).div_const x)
  intro j
  have hmin : min (1 : ℝ) ((1 / x) * (j : ℝ)) = min x j / x := by
    have hmul : (1 / x) * (j : ℝ) = (j : ℝ) / x := by ring
    rw [hmul]
    simpa only [div_self hxpos.ne'] using min_div_div_right hxpos.le x (j : ℝ)
  calc
    atomResidual j (1 / x) ≤ (j : ℝ) * min 1 ((1 / x) * (j : ℝ)) :=
      atomResidual_le_min j hs hs1
    _ = (j : ℝ) * min x j / x := by rw [hmin]; ring

theorem scaled_tailFirstMoment_le_ellStar (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {x A : ℝ} (hx : 1 ≤ x) (hA : 1 < A) :
    (1 - 1 / A) * tailFirstMoment μ (A * x) ≤ ellStar μ x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hApos : 0 < A := zero_lt_one.trans hA
  have hs : 0 < 1 / x := one_div_pos.mpr hxpos
  have hs1 : 1 / x ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hx).trans_eq (by norm_num)
  rw [tailFirstMoment, ← integral_const_mul,
    ellStar, ell_eq_integral_atomResidual μ hm hs.le hs1]
  apply integral_mono
    ((Law.integrable_threshold_natCast_of_critical μ hm (A * x)).const_mul (1 - 1 / A))
    (integrable_atomResidual μ hm hs.le hs1)
  intro j
  change (1 - 1 / A) * (if A * x ≤ (j : ℝ) then (j : ℝ) else 0) ≤ _
  by_cases hj : A * x ≤ (j : ℝ)
  · rw [ite_eq_left hj]
    have hxj : x ≤ (j : ℝ) / A := (le_div_iff₀ hApos).mpr (by simpa only [mul_comm] using hj)
    have hlow := atomResidual_ge_sub_inv j hs hs1
    simp only [one_div_one_div] at hlow
    calc
      (1 - 1 / A) * (j : ℝ) = (j : ℝ) - (j : ℝ) / A := by ring
      _ ≤ (j : ℝ) - x := sub_le_sub_left hxj _
      _ ≤ atomResidual j (1 / x) := hlow
  · rw [ite_eq_right hj, mul_zero]
    exact atomResidual_nonneg j hs.le hs1

/-- Source lines 712–718, on the real cutoffs used in the normalization:
the actual PGF-defined residual and actual offspring-tail expectation agree
asymptotically. Its denominator is already proved positive everywhere. -/
theorem ellStar_div_tailFirstMoment_tendsto_one (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Tendsto (fun x : ℝ => ellStar μ x / tailFirstMoment μ x) atTop (𝓝 1) := by
  have hT : ∀ x : ℝ, 0 < tailFirstMoment μ x := hμ.tailFirstMoment_pos
  have hslow := tailFirstMoment_slowlyVarying μ hμ
  have hmean := Probability.antitone_slowlyVarying_integral_tendsto_one
    (antitone_tailFirstMoment μ hμ.1) hT hslow
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let A : ℝ := 2 + (1 - a)⁻¹
    have hd : 0 < 1 - a := sub_pos.mpr ha
    have hA : 1 < A := by dsimp [A]; have := inv_pos.mpr hd; linarith
    have hApos : 0 < A := zero_lt_one.trans hA
    have hconst : a < 1 - 1 / A := by
      have hproduct : 1 < (1 - a) * A := by
        dsimp [A]
        rw [mul_add, mul_inv_cancel₀ hd.ne']
        nlinarith
      have hi : 1 / A < 1 - a := (div_lt_iff₀ hApos).mpr hproduct
      linarith
    have hlim : Tendsto (fun x : ℝ =>
        (1 - 1 / A) * (tailFirstMoment μ (A * x) / tailFirstMoment μ x))
        atTop (𝓝 (1 - 1 / A)) := by
      simpa only [mul_one] using (hslow A hApos).const_mul (1 - 1 / A)
    filter_upwards [hlim.eventually (eventually_gt_nhds hconst), eventually_ge_atTop (1 : ℝ)]
      with x hx hx1
    apply hx.trans_le
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (scaled_tailFirstMoment_le_ellStar μ hμ.1 hx1 hA) (hT x).le
  · intro b hb
    filter_upwards [hmean.eventually (eventually_lt_nhds hb), eventually_ge_atTop (1 : ℝ)]
      with x hx hx1
    apply lt_of_le_of_lt _ hx
    calc
      ellStar μ x / tailFirstMoment μ x ≤
          ((∫ t in (0 : ℝ)..x, tailFirstMoment μ t) / x) / tailFirstMoment μ x :=
        div_le_div_of_nonneg_right (ellStar_le_tailFirstMoment_area μ hμ.1 hx1) (hT x).le
      _ = (∫ t in (0 : ℝ)..x, tailFirstMoment μ t) / (x * tailFirstMoment μ x) := by ring

end CriticalTrees.Cauchy
