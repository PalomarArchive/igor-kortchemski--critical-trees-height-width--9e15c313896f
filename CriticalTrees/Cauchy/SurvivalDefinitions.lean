module

public import CriticalTrees.Law.CriticalSupport
public import CriticalTrees.LocallyFinite.Extinction

/-! # Actual survival probabilities and the critical PGF residual

Definitions for source equations (ell) and the survival recurrence, lines
803–815. Algebraic identities involving the real PGF are used on `[0,1]`.
No Cauchy asymptotic property is bundled into these definitions.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

/-- The actual offspring probability generating function, in real coordinates. -/
noncomputable def pgf (μ : PMF ℕ) (s : ℝ) : ℝ :=
  (offspringGF μ.toMeasure (ENNReal.ofReal s)).toReal

/-- Probability that the actual Bienaymé tree has a vertex at depth `n`.
The complement of extinction also includes infinite trees, when present. -/
noncomputable def survival (μ : PMF ℕ) (n : ℕ) : ℝ :=
  (LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.extinctBy n)ᶜ).toReal

/-- Critical PGF residual. Real division supplies the value zero at `s=0`;
source identities are restricted to `0≤s≤1`. -/
noncomputable def ell (μ : PMF ℕ) (s : ℝ) : ℝ :=
  (pgf μ (1 - s) - (1 - s)) / s

/-- Coefficient indexed by `k`: the source tail `μ([k+2,∞))`. -/
noncomputable def tailCoefficient (μ : PMF ℕ) (k : ℕ) : ℝ :=
  (μ.toMeasure {j : ℕ | k + 2 ≤ j}).toReal

end CriticalTrees.Cauchy
