module

public import CriticalTrees.Cauchy.HeightLimit
public import CriticalTrees.Cauchy.ForestHeightLaw
public import CriticalTrees.Cauchy.MainWidthProof

/-! # Provider for source `thm:heightCauchy0` -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem heightCauchy_height (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsOffspringQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal) atTop (𝓝 0) :=
  heightCauchy_height_of_dTVLoc_forest μ hμ (dTVLocConclusion_of_localCauchy μ hμ)
    (fun m K h => forest_height_upper μ hμ.1 m K h)
    (fun m K h => forest_height_lower μ hμ.1 m K h) ha hε

theorem thm_heightCauchy (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsOffspringQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal)
      atTop (𝓝 0) :=
  ⟨heightCauchy_height μ hμ ha hε, heightCauchy_width μ hμ ha hε⟩

end CriticalTrees.Cauchy
