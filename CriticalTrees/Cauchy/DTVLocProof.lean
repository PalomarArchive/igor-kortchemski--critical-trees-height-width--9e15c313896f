module

public import CriticalTrees.Cauchy.DTVLoc
public import CriticalTrees.Cauchy.LocalBridge
public import CriticalTrees.Cauchy.QuantileExistence
public import CriticalTrees.Cauchy.WidthLimit

/-! # Provider for source `thm:dTVLoc`

Combines the conditional total-variation estimate `dTVLoc_of_local` with the local
one-big-jump estimate `bridge_local_asymptotic`, for an increment quantile supplied by
`exists_isStepQuantile`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem thm_dTVLoc (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε) ∧
    (∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.bfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε) := by
  obtain ⟨a, ha⟩ := exists_isStepQuantile μ hμ
  exact dTVLoc_of_local μ hμ ha (bridge_local_asymptotic μ hμ ha) hε

/-- The total-variation conclusion in the form used by the width and height providers. -/
theorem dTVLocConclusion_of_localCauchy (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    DTVLocConclusion μ := fun _ hε => thm_dTVLoc μ hμ hε

end CriticalTrees.Cauchy
