module

public import CriticalTrees.Cauchy.WidthLimit
public import CriticalTrees.Cauchy.DTVLocProof

/-! # Provider for source `cor:width` and the width half of `thm:heightCauchy0` -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem cor_width (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / centering μ a n - 1|}).toReal)
      atTop (𝓝 0) :=
  cor_width_of_dTVLoc μ hμ (dTVLocConclusion_of_localCauchy μ hμ) ha hε

theorem heightCauchy_width (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsOffspringQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal)
      atTop (𝓝 0) :=
  heightCauchy_width_of_dTVLoc μ hμ (dTVLocConclusion_of_localCauchy μ hμ) ha hε

end CriticalTrees.Cauchy
