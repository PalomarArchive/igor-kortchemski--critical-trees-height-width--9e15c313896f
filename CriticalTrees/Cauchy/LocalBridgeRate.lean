module

public import CriticalTrees.Cauchy.ScaleKeyProofs
public import CriticalTrees.Cauchy.MaximalWeakLaw
import Mathlib.Tactic

/-! # Rate comparison for the negligible no-large-jump contribution -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Potter controls the product of the growing scale ratio with seven powers
of the vanishing large-jump rate. This is the final comparison in Lemma 4. -/
theorem bridge_rate_seventh_mul_scale_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => ((n : ℝ) * L (centering μ a n) / centering μ a n) ^ 7 *
      (centering μ a n / a n)) atTop (𝓝 0) := by
  have hat := ha.tendsto_atTop hμ
  have hbt := centering_tendsto_atTop μ hμ ha hat
  have hab := (rk_anbn μ hμ L hmeas hpos hL hmass ha).2.2.2.2.2.1
  have hab1 := hab.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨C, B, hC, hB, hpot⟩ := Probability.exists_slowlyVarying_potter_upper
    hmeas hpos hL (by norm_num : (0 : ℝ) < 1 / 2)
  have hq := (ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass).eventually
    (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hbound : ∀ᶠ n : ℕ in atTop,
      (((n : ℝ) * L (centering μ a n) / centering μ a n) ^ 2 *
        (centering μ a n / a n)) ≤ 4 * C ^ 2 := by
    filter_upwards [hat.eventually_ge_atTop B, hat.eventually_gt_atTop 0,
      hbt.eventually_gt_atTop 0, hat.eventually hpos, hbt.eventually hpos, hab1, hq]
      with n hnB han hbn hLa hLb habn hqn
    have habn' : a n ≤ centering μ a n := ((div_lt_one hbn).mp habn).le
    have hp := hpot (a n) (centering μ a n) hnB habn'
    rw [← Real.sqrt_eq_rpow] at hp
    have hpsq := pow_le_pow_left₀ (by positivity : 0 ≤ L (centering μ a n) / L (a n)) hp 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hpsq
    have hquot : (L (centering μ a n) / L (a n)) ^ 2 /
        (centering μ a n / a n) ≤ C ^ 2 :=
      (div_le_iff₀ (div_pos hbn han)).mpr hpsq
    have hq0 : 0 ≤ (n : ℝ) * L (a n) / a n := by positivity
    have hqsq : ((n : ℝ) * L (a n) / a n) ^ 2 ≤ 4 := by nlinarith
    have heq : ((n : ℝ) * L (centering μ a n) / centering μ a n) ^ 2 *
        (centering μ a n / a n) =
        ((n : ℝ) * L (a n) / a n) ^ 2 *
          ((L (centering μ a n) / L (a n)) ^ 2 / (centering μ a n / a n)) := by
      field_simp
    rw [heq]
    exact mul_le_mul hqsq hquot (by positivity) (by norm_num)
  have hr := centering_witness_ratio_tendsto_zero μ hμ L hmeas hpos hL hmass ha
  have hlim : Tendsto (fun n : ℕ => (4 * C ^ 2) *
      ((n : ℝ) * L (centering μ a n) / centering μ a n) ^ 5) atTop (𝓝 0) := by
    simpa using (hr.pow 5).const_mul (4 * C ^ 2)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hat.eventually_gt_atTop 0, hbt.eventually_gt_atTop 0,
      hbt.eventually hpos] with n han hbn hLn
    positivity
  · filter_upwards [hbound, hbt.eventually_gt_atTop 0, hbt.eventually hpos] with n hn hbn hLn
    have hh := mul_le_mul_of_nonneg_left hn
      (by positivity : 0 ≤ ((n : ℝ) * L (centering μ a n) / centering μ a n) ^ 5)
    convert hh using 1 <;> ring

end CriticalTrees.Cauchy
