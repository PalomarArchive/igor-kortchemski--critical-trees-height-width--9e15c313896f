module

public import CriticalTrees.Cauchy.LocalMass
public import Mathlib.MeasureTheory.Function.Floor

/-! # Explicit local-Cauchy hypotheses

Measurability is the cited standard convention for slow variation; eventual
positivity deliberately weakens positivity everywhere. Both are explicit.
No tail estimate, uniform-convergence result,
or limit law is included. The canonical floor profile offers the source's
sequence formulation; its relation to a real witness is a separate obligation.
The real-witness interface and one-way sequence bridge have independent
statement-review PASS in `docs/source-reviews/local-cauchy-early-review.txt`.
-/

@[expose] public section

open Filter MeasureTheory

namespace CriticalTrees.Cauchy

noncomputable def localMassCoefficient (μ : PMF ℕ) (n : ℕ) : ℝ :=
  (n : ℝ)^2 * (μ n).toReal

noncomputable def localMassProfile (μ : PMF ℕ) (x : ℝ) : ℝ :=
  localMassCoefficient μ ⌊x⌋₊

/-- Standard real-function local-Cauchy assumption, with regularity exposed. -/
def IsLocalCauchy (μ : PMF ℕ) : Prop :=
  Law.IsCritical μ ∧ ∃ L : ℝ → ℝ, Measurable L ∧
    (∀ᶠ x : ℝ in atTop, 0 < L x) ∧ StableTrees.SlowlyVarying L ∧
    ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ)^2

end CriticalTrees.Cauchy
