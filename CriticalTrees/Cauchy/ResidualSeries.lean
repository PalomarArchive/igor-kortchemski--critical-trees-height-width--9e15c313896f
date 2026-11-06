module

public import CriticalTrees.Cauchy.PGFSeries
public import CriticalTrees.Probability.BernoulliDeficit

/-! # The actual PGF residual as a nonnegative summable series -/

@[expose] public section

namespace CriticalTrees.Cauchy

theorem summable_residual_series (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    Summable (fun k => tailCoefficient μ k * (1 - (1 - s) ^ (k + 1))) := by
  have h := (summable_tailCoefficient μ hm).sub
    (summable_tail_powers μ hm (sub_nonneg.mpr hsone) (by linarith : 1 - s ≤ 1))
  simpa only [mul_sub, mul_one] using h

theorem ell_eq_tail_series (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    ell μ s = ∑' k : ℕ, tailCoefficient μ k * (1 - (1 - s) ^ (k + 1)) := by
  by_cases hz : s = 0
  · simp [hz, ell]
  have hp := pgf_eq_tail_powers μ hm (sub_nonneg.mpr hsone) (by linarith : 1 - s ≤ 1)
  have hsum : (∑' k : ℕ, tailCoefficient μ k * (1 - (1 - s) ^ (k + 1))) =
      (μ 0).toReal - ∑' k : ℕ, tailCoefficient μ k * (1 - s) ^ (k + 1) := by
    simp_rw [mul_sub, mul_one]
    rw [(summable_tailCoefficient μ hm).tsum_sub
      (summable_tail_powers μ hm (sub_nonneg.mpr hsone) (by linarith : 1 - s ≤ 1)),
      tsum_tailCoefficient μ hm]
  rw [ell, hp, hsum]
  field_simp [hz]
  ring

theorem ell_nonneg (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) : 0 ≤ ell μ s := by
  rw [ell_eq_tail_series μ hm hs hsone]
  exact tsum_nonneg fun k => mul_nonneg (tailCoefficient_nonneg μ k)
    (Probability.bernoulli_deficit_bounds (k + 1) hs hsone).1

theorem ell_le_zero_atom (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) : ell μ s ≤ (μ 0).toReal := by
  rw [ell_eq_tail_series μ hm hs hsone, ← tsum_tailCoefficient μ hm]
  apply (summable_residual_series μ hm hs hsone).tsum_le_tsum _ (summable_tailCoefficient μ hm)
  intro k
  exact mul_le_of_le_one_right (tailCoefficient_nonneg μ k)
    (Probability.bernoulli_deficit_bounds (k + 1) hs hsone).2

theorem ell_cross_le (μ : PMF ℕ) (hm : Law.IsCritical μ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : x * ell μ y ≤ y * ell μ x := by
  rw [ell_eq_tail_series μ hm (hx.trans hxy) hy, ell_eq_tail_series μ hm hx (hxy.trans hy),
    ← tsum_mul_left, ← tsum_mul_left]
  apply ((summable_residual_series μ hm (hx.trans hxy) hy).mul_left x).tsum_le_tsum _
    ((summable_residual_series μ hm hx (hxy.trans hy)).mul_left y)
  intro k
  have h := mul_le_mul_of_nonneg_left (Probability.bernoulli_deficit_cross_le (k + 1) hx hxy hy)
    (tailCoefficient_nonneg μ k)
  nlinarith only [h]

end CriticalTrees.Cauchy
