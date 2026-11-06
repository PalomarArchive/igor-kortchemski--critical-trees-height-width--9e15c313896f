module

public import CriticalTrees.Universal.Main
public import CriticalTrees.Optimality.Main
public import CriticalTrees.Optimality.KeyStochasticOrder
public import CriticalTrees.Cauchy.KeyMainStatements

/-! # Main results of *Critical trees are neither too short nor too fat*

Public names for the paper's headline results (Addario-Berry, Donderwinkel and Kortchemski,
arXiv:2311.06163), used by the Palomar Challenge `Challenge.MainResults`:

* `Universal.critical_height_width` — `thm:height_critical0`;
* `Optimality.critical_short_wide` — `thm:critical_short_trees0`;
* `Cauchy.cauchy_height_width` — `thm:heightCauchy0`;
* `Cauchy.cauchy_height_mul_width` — `cor:hw`;
* `Optimality.stochastic_order_height` — `thm:stochastic_order` (AD22, Theorem 9).

The Cauchy results restate the user-approved frozen key statements
`Cauchy.key_thm_heightCauchy` and `Cauchy.key_cor_hw`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Cauchy

/-- Source `thm:heightCauchy0`: under the local Cauchy hypothesis, for any sequence `a` with
`n P(Y ≥ a n) → 1`, `Height / h n → 1` and `Width / (n E[Y 1{Y ≥ a n}]) → 1` in probability. -/
theorem cauchy_height_width (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsOffspringQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal)
      atTop (𝓝 0) :=
  key_thm_heightCauchy μ hμ ha hε

/-- Source `cor:hw`: under the local Cauchy hypothesis, `Height · Width = O_P(n log n)`. -/
theorem cauchy_height_mul_width (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (Law.sizeLaw μ n {t : PlaneTree |
        K * ((n : ℝ) * Real.log (n : ℝ)) < (t.height : ℝ) * (t.width : ℝ)}).toReal ≤ δ :=
  key_cor_hw μ hμ

end CriticalTrees.Cauchy
