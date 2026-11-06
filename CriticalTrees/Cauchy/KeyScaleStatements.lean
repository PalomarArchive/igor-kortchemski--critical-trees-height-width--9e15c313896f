module

public import CriticalTrees.Cauchy.ScaleSequences
public import CriticalTrees.Cauchy.LocalCauchyDefinitions
public import CriticalTrees.Cauchy.SurvivalDefinitions
public import CriticalTrees.Cauchy.ScaleKeyProofs

/-! # Key statements: Cauchy scaling constants and survival at the height scale

Frozen key statements for source `lem:equiv` (700–706), `rk:anbn` (724–727),
`lem:cvproba` (739–744) and the scale facts `eq:hnbn` (948–969), sealed on
6 November 2026 by the provider theorems of `ScaleKeyProofs` (reviews in
docs/source-reviews/).

Quantiles: `a` is a Section 3 increment quantile (`n P(X ≥ a n) → 1`), as in
`eq:defanbn`; `a'` is an introduction offspring quantile (`n P(Y ≥ a' n) → 1`),
as in `eq:hn`. Both are arbitrary sequences satisfying the printed condition.
Where the source uses one symbol for both, the statements cover both readings.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Source `lem:equiv`: `b n ∼ n E[Y 1{Y ≥ a n}]` and `h n ∼ V(b n)`.
The first two conjuncts give the width scale for either quantile convention;
the last two give the height equivalent for `h` built from either quantile. -/
theorem key_lem_equiv (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a' : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') :
    Tendsto (fun n : ℕ => centering μ a n / widthScale μ a n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => centering μ a n / widthScale μ a' n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => heightScale μ a' n / scaleIntegral μ (centering μ a n))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => heightScale μ a n / scaleIntegral μ (centering μ a n))
      atTop (𝓝 1) := by
  exact lem_equiv μ hμ ha ha'

/-- Source `rk:anbn`, for every witness `L` of the local-Cauchy hypothesis:
`n L(a n) ∼ a n`; `a` and `b` are regularly varying of index one; `b n → ∞`;
`b n ∼ n ℓ⋆(a n)`; `a n / b n → 0`; and `L = o(ℓ⋆)`. -/
theorem key_rk_anbn (μ : PMF ℕ) (hμ : IsLocalCauchy μ) (L : ℝ → ℝ)
    (hLmeas : Measurable L) (hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ => (n : ℝ) * L (a n) / a n) atTop (𝓝 1) ∧
    SeqRegularlyVaryingOne a ∧
    SeqRegularlyVaryingOne (centering μ a) ∧
    Tendsto (centering μ a) atTop atTop ∧
    Tendsto (fun n : ℕ => centering μ a n / ((n : ℝ) * ellStar μ (a n))) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => a n / centering μ a n) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => L x / ellStar μ x) atTop (𝓝 0) := by
  exact rk_anbn μ hμ L hLmeas hLpos hL hmass ha

/-- Source `lem:cvproba`, with `Q_x = P(Height ≥ x) = survival μ ⌈x⌉₊` at a real
threshold `x` (heights are integers; `survival μ 0 = 1`). Stated for the height
scale built from the introduction quantile `a'`, as in `eq:hn`. -/
theorem key_lem_cvproba (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a' : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      centering μ a n * survival μ ⌈(1 + ε) * heightScale μ a' n⌉₊) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      centering μ a n * survival μ ⌈(1 - ε) * heightScale μ a' n⌉₊) atTop atTop := by
  exact lem_cvproba μ hμ ha ha' hε

/-- Source `lem:cvproba`, reading `h` as built from the increment quantile `a`. -/
theorem key_lem_cvproba_step (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      centering μ a n * survival μ ⌈(1 + ε) * heightScale μ a n⌉₊) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      centering μ a n * survival μ ⌈(1 - ε) * heightScale μ a n⌉₊) atTop atTop := by
  exact lem_cvproba_step μ hμ ha hε

/-- Source `eq:hnbn` and the preceding sentence (948–969): `b n = o(n)`,
`log (b n) ∼ log n`, and `h n / log n → ∞`. -/
theorem key_scale_orders (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a' : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') :
    Tendsto (fun n : ℕ => centering μ a n / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.log (centering μ a n) / Real.log (n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => heightScale μ a' n / Real.log (n : ℝ)) atTop atTop := by
  exact scale_orders μ hμ ha ha'

end CriticalTrees.Cauchy
