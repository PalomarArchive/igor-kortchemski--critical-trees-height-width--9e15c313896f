module

public import CriticalTrees.Cauchy.ScaleSequences
public import CriticalTrees.Cauchy.LocalCauchyDefinitions
public import CriticalTrees.Law.Conditioned
public import CriticalTrees.Tree.Geometry
public import CriticalTrees.Cauchy.MainWidthProof
public import CriticalTrees.Cauchy.MainHeightProof
public import CriticalTrees.Cauchy.HeightWidthProduct

/-! # Key statements: Cauchy main results

Frozen key statements for source `thm:heightCauchy0` (318–322), `cor:hw`
(324–327) and `cor:width` (644–648), with the actual size-conditioned law
`Law.sizeLaw`. Heights count edges. Under the local-Cauchy hypothesis every
large size is admissible, so the limits are along all sizes, as printed.
Convergence in probability to `1` is stated through deviation events, and
`O_P` through uniform tail bounds. All holes were sealed on 6 November 2026 by provider theorems (reviews in
docs/source-reviews/).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Cauchy

/-- Source `thm:heightCauchy0`: for any introduction quantile `a`
(`n P(Y ≥ a n) → 1`), `Height / h n → 1` and `Width / (n E[Y 1{Y ≥ a n}]) → 1`
in probability under the size-`n` conditioned law. -/
theorem key_thm_heightCauchy (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsOffspringQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal)
      atTop (𝓝 0) := by
  exact thm_heightCauchy μ hμ ha hε

/-- Source `cor:width`: for any increment quantile `a` (`n P(X ≥ a n) → 1`),
`Width / b n → 1` in probability. -/
theorem key_cor_width (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / centering μ a n - 1|}).toReal)
      atTop (𝓝 0) := by
  exact cor_width μ hμ ha hε

/-- Source `cor:hw`: `Height · Width = O_P(n log n)`. -/
theorem key_cor_hw (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (Law.sizeLaw μ n {t : PlaneTree |
        K * ((n : ℝ) * Real.log (n : ℝ)) < (t.height : ℝ) * (t.width : ℝ)}).toReal ≤ δ := by
  exact cor_hw_of_limits μ hμ (fun a ha ε hε => thm_heightCauchy μ hμ ha hε)

end CriticalTrees.Cauchy
