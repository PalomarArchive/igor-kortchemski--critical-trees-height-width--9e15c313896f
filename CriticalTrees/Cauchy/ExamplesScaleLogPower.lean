module

public import CriticalTrees.Cauchy.ExamplesLawLogPower

/-! # Integral and quantile scales in the first example -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem logPower_scaleIntegral_of_ellStar (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β)
    (hell : Tendsto (fun x : ℝ => ellStar μ x / (Real.log x) ^ (-β)) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaleIntegral μ x /
      ((Real.log x) ^ (1 + β) / (1 + β))) atTop (𝓝 1) := by
  let D : ℝ → ℝ := fun x => (Real.log x) ^ (1 + β) / (1 + β)
  let v : ℝ → ℝ := fun x => (Real.log x) ^ β / x
  let u : ℝ → ℝ := fun x => 1 / (x * ellStar μ x)
  have hp : 0 < 1 + β := by linarith
  have hD : Tendsto D atTop atTop :=
    ((tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop).atTop_div_const hp
  have hv : ∀ ⦃b : ℝ⦄, 2 ≤ b → IntervalIntegrable v volume 2 b := by
    intro b hb
    apply ContinuousOn.intervalIntegrable_of_Icc hb
    apply ContinuousOn.div
    · apply ContinuousOn.rpow_const
      · apply Real.continuousOn_log.mono
        intro x hx
        exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
      · intro x hx
        exact Or.inl (Real.log_pos (show (1 : ℝ) < x by linarith [hx.1])).ne'
    · exact continuousOn_id
    · intro x hx
      exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
  have hu : ∀ ⦃b : ℝ⦄, 2 ≤ b → IntervalIntegrable u volume 2 b := by
    intro b hb
    exact ((continuousOn_scaleIntegrand μ hμ.1 hμ.nonunary).mono
      (fun x hx => show (1 : ℝ) ≤ x from (by norm_num : (1 : ℝ) ≤ 2).trans hx.1)).intervalIntegrable_of_Icc hb
  have hI : Tendsto (fun b : ℝ => ∫ t in (2 : ℝ)..b, v t) atTop atTop := by
    apply (tendsto_atTop_add_const_right atTop (-(D 2)) hD).congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with b hb
    symm
    simpa only [D, v, show (1 + β) - 1 = β by ring, sub_eq_add_neg] using
      integral_log_rpow_div hp.ne' (by norm_num : (1 : ℝ) < 2) hb
  have hratio : Tendsto (fun x : ℝ => u x / v x) atTop (𝓝 1) := by
    have hi := hell.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    simp only [inv_div, inv_one] at hi
    apply hi.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := by linarith
    have he := ellStar_pos μ hμ.1 hμ.nonunary (by linarith : (1 : ℝ) ≤ x)
    have hl := Real.log_pos hx1
    dsimp only [u, v]
    rw [Real.rpow_neg hl.le]
    field_simp [(zero_lt_one.trans hx1).ne', he.ne', (Real.rpow_pos_of_pos hl β).ne']
  have hcomp := Probability.intervalIntegral_div_intervalIntegral_tendsto_one hu hv
    (fun x hx => div_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith : (1 : ℝ) < x)) β)
      (by linarith : (0 : ℝ) < x)) hI hratio
  have hmodel : Tendsto (fun b : ℝ => (∫ t in (2 : ℝ)..b, v t) / D b) atTop (𝓝 1) :=
    logPower_scale_integral_tendsto hβ (by norm_num)
  have hmain := hcomp.mul hmodel
  simp only [one_mul] at hmain
  have htail : Tendsto (fun b : ℝ => (∫ t in (2 : ℝ)..b, u t) / D b) atTop (𝓝 1) := by
    apply hmain.congr'
    filter_upwards [hI.eventually_gt_atTop 0] with b hb
    exact div_mul_div_cancel₀ hb.ne'
  have hconst : Tendsto (fun b : ℝ => scaleIntegral μ 2 / D b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD
  have hsum := hconst.add htail
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with b hb
  rw [← add_div]
  congr 1
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_scaleIntegrand μ hμ.1 hμ.nonunary (by norm_num : (1 : ℝ) ≤ 2)) (hu hb)

/-- Example 1, the actual integral scale. -/
theorem example1_scaleIntegral (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {β : ℝ} (hβ : 0 < β)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      (β * (Real.log (n : ℝ)) ^ (-1 - β))) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaleIntegral μ x /
      ((Real.log x) ^ (1 + β) / (1 + β))) atTop (𝓝 1) :=
  logPower_scaleIntegral_of_ellStar μ hμ hβ (example1_ellStar μ hμ hβ hcoeff)

end CriticalTrees.Cauchy
