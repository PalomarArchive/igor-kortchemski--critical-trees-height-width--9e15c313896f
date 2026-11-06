module

public import CriticalTrees.Cauchy.ScaleDefinitions
public import CriticalTrees.Cauchy.IntegralScale
public import CriticalTrees.Probability.ReciprocalIntegral

/-! # Identification with the paper's PGF and integral scale notation -/

@[expose] public section

namespace CriticalTrees.Cauchy

@[simp] theorem ellStar_reciprocal (μ : PMF ℕ) (s : ℝ) :
    ellStar μ (1 / s) = ell μ s := by
  simp only [ellStar, one_div, inv_inv]

theorem pgf_eq_ellStar (μ : PMF ℕ) (s : ℝ) (_hs : 0 ≤ s) (hsone : s < 1) :
    pgf μ s = s + (1 - s) * ellStar μ (1 / (1 - s)) := by
  rw [ellStar_reciprocal, ell, sub_sub_cancel]
  field_simp
  ring

theorem survivalScale_eq_scaleIntegral (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) (s : ℝ) (hs : 0 < s) (hsone : s ≤ 1) :
    survivalScale μ s = scaleIntegral μ (1 / s) := by
  unfold survivalScale scaleIntegral
  rw [Probability.integral_eq_reciprocal_substitution
    (continuousOn_inverse_residual μ hm hne) hs hsone]
  apply intervalIntegral.integral_congr
  intro y hy
  have hbound : 1 ≤ 1 / s := one_le_one_div hs hsone
  have hypos : 0 < y := by
    rw [Set.uIcc_of_le hbound] at hy
    exact zero_lt_one.trans_le hy.1
  dsimp [ellStar]
  field_simp

end CriticalTrees.Cauchy
