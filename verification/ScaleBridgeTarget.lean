module

import CriticalTrees.Cauchy.ScaleDefinitions
import CriticalTrees.StableTrees.Defs
open CriticalTrees
set_option pp.funBinderTypes true

-- Minimal consequence of the explicit source local mass representation.
-- No measurability/monotonicity, positive coefficients, or scale estimates assumed.
#check (∀ (μ : PMF ℕ) (L : ℝ → ℝ), StableTrees.SlowlyVarying L →
  (∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ)^2) → μ 1 ≠ 1)
#check (∀ (μ : PMF ℕ) (s : ℝ), 0 ≤ s → s < 1 →
  Cauchy.pgf μ s = s + (1 - s) * Cauchy.ellStar μ (1 / (1 - s)))
#check (∀ (μ : PMF ℕ), Law.IsCritical μ → μ 1 ≠ 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
  Cauchy.survivalScale μ s = Cauchy.scaleIntegral μ (1 / s))
#print StableTrees.SlowlyVarying
#print Cauchy.ellStar
#print Cauchy.scaleIntegral
