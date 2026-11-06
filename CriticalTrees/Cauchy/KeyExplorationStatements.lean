module

public import CriticalTrees.Cauchy.ArtificialExcursion
public import CriticalTrees.Cauchy.ScaleSequences
public import CriticalTrees.Cauchy.LocalCauchyDefinitions
public import CriticalTrees.Law.Conditioned
public import CriticalTrees.Cauchy.DTVLocProof
public import CriticalTrees.Cauchy.FunctionalLimitProof

/-! # Key statements: exploration processes of Cauchy trees

Frozen key statements for source `thm:dTVLoc` (KR19 Theorem 21, lines
620–627) and `prop:functional_conv_W` / `prop:W` (KR19 Proposition 24, lines
633–640), for both the lexicographic (`dfsPath`) and breadth-first (`bfsPath`)
explorations. Total variation on the countable path space is the supremum over
all events. All holes were sealed on 6 November 2026 by provider theorems (reviews in
docs/source-reviews/).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Source `thm:dTVLoc`: `d_TV(W^∗(T_n), Z⁽ⁿ⁾) → 0` for `∗ ∈ {lex, bfs}`. -/
theorem key_thm_dTVLoc (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε) ∧
    (∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.bfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε) := by
  exact thm_dTVLoc μ hμ hε

/-- Source `prop:W`: for an increment quantile `a` and `b n = centering μ a n`,
`(W^∗_{⌊nt⌋}(T_n)/b n)_{t ∈ [-1,1]}` converges in distribution in `D([-1,1])`
to `(1 - t)1{t ≥ 0}`; as the limit is deterministic, this is convergence in
probability for the Skorokhod `J₁` distance. -/
theorem key_prop_W (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n {t : PlaneTree |
      ¬ SkorokhodClose ε (rescaledPath t.dfsPath n (centering μ a n)) linearJumpLimit}).toReal)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n {t : PlaneTree |
      ¬ SkorokhodClose ε (rescaledPath t.bfsPath n (centering μ a n)) linearJumpLimit}).toReal)
      atTop (𝓝 0) := by
  exact prop_W μ hμ ha hε

end CriticalTrees.Cauchy
