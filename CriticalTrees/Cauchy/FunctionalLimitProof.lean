module

public import CriticalTrees.Cauchy.FunctionalLimit
public import CriticalTrees.Cauchy.DTVLocProof

/-! # Provider for source `prop:functional_conv_W` / `prop:W` -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem prop_W (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n {t : PlaneTree |
      ¬ SkorokhodClose ε (rescaledPath t.dfsPath n (centering μ a n)) linearJumpLimit}).toReal)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n {t : PlaneTree |
      ¬ SkorokhodClose ε (rescaledPath t.bfsPath n (centering μ a n)) linearJumpLimit}).toReal)
      atTop (𝓝 0) :=
  prop_W_of_dTVLoc μ hμ (dTVLocConclusion_of_localCauchy μ hμ) ha hε

end CriticalTrees.Cauchy
