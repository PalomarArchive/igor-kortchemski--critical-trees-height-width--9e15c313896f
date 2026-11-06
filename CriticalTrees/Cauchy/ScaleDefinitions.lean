module

public import CriticalTrees.Cauchy.InverseDefinitions

/-! # The PGF-defined source scale function

The slow variation asserted under the local-Cauchy hypothesis is a theorem
still to prove, not part of either definition.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

noncomputable def ellStar (μ : PMF ℕ) (x : ℝ) : ℝ := ell μ (1 / x)

noncomputable def scaleIntegral (μ : PMF ℕ) (y : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..y, 1 / (x * ellStar μ x)

end CriticalTrees.Cauchy
