module

public import CriticalTrees.Cauchy.ResidualBounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Regularity of the actual critical PGF residual

The summable tail series supplies monotonicity and continuity up to both
endpoints, without an additional regularity hypothesis on the offspring law.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

/-- The residual increases on the entire unit interval. -/
theorem monotoneOn_ell (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    MonotoneOn (ell μ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [ell_eq_tail_series μ hm hx.1 hx.2, ell_eq_tail_series μ hm hy.1 hy.2]
  apply (summable_residual_series μ hm hx.1 hx.2).tsum_le_tsum _
    (summable_residual_series μ hm hy.1 hy.2)
  intro k
  have hp : (1 - y) ^ (k + 1) ≤ (1 - x) ^ (k + 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy 1) _
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1) (tailCoefficient_nonneg μ k)

/-- The summable coefficients dominate every term uniformly on `[0,1]`. -/
theorem norm_residual_series_term_le (μ : PMF ℕ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    ‖tailCoefficient μ k * (1 - (1 - x) ^ (k + 1))‖ ≤ tailCoefficient μ k := by
  have hd := Probability.bernoulli_deficit_bounds (k + 1) hx.1 hx.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tailCoefficient_nonneg μ k) hd.1)]
  exact mul_le_of_le_one_right (tailCoefficient_nonneg μ k) hd.2

/-- Uniform convergence of the actual tail series proves endpoint continuity. -/
theorem continuousOn_ell (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    ContinuousOn (ell μ) (Set.Icc 0 1) := by
  have hseries : ContinuousOn
      (fun x : ℝ => ∑' k : ℕ, tailCoefficient μ k * (1 - (1 - x) ^ (k + 1)))
      (Set.Icc 0 1) := by
    apply continuousOn_tsum (u := tailCoefficient μ)
    · intro k
      exact (continuous_const.mul
        (continuous_const.sub ((continuous_const.sub continuous_id).pow (k + 1)))).continuousOn
    · exact summable_tailCoefficient μ hm
    · intro k x hx
      exact norm_residual_series_term_le μ k hx
  exact hseries.congr fun x hx => ell_eq_tail_series μ hm hx.1 hx.2

/-- Positivity of the residual makes `x * ell x` strictly increasing away from
zero. No strict monotonicity of the offspring coefficients is assumed. -/
theorem strictMonoOn_mul_ell (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    StrictMonoOn (fun x : ℝ => x * ell μ x) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hepos := ell_pos μ hm hne hx.1 hx.2
  have hemono := monotoneOn_ell μ hm ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy.le
  exact (mul_lt_mul_of_pos_right hxy hepos).trans_le
    (mul_le_mul_of_nonneg_left hemono hy.1.le)

end CriticalTrees.Cauchy
