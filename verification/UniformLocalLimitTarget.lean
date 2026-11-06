module

import CriticalTrees
open MeasureTheory
open scoped ENNReal BigOperators
-- Corrected source lem:local, with both the sigma and Gaussian normalizing factors.
-- Finite third moment is explicit so totalized real integrals cannot hide infinity.
#check (∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → γ < 1/2 →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ p : PMF ℤ,
      Integrable (fun z : ℤ => |(z:ℝ)|^3) p.toMeasure →
      γ < (p (-1)).toReal → γ < (p 0).toReal →
      (∫ z : ℤ, (z:ℝ)^2 ∂p.toMeasure) < α →
      (∫ z : ℤ, |(z:ℝ)|^3 ∂p.toMeasure) < β →
      let mean := ∫ z : ℤ, (z:ℝ) ∂p.toMeasure
      let σ := Real.sqrt (∫ z : ℤ, ((z:ℝ)-mean)^2 ∂p.toMeasure)
      ∀ n : ℕ, N < n → ∀ k : ℤ,
        |σ * Real.sqrt (n:ℝ) *
          ((Measure.pi (fun _ : Fin n => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal -
          (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(((k:ℝ)-(n:ℝ)*mean)/(σ*Real.sqrt (n:ℝ)))^2/2)|
          ≤ C/Real.sqrt (n:ℝ))
#check @CriticalTrees.Optimality.maxDegree_restricted_ratio
#check @CriticalTrees.Optimality.maxDegree_restricted_ratio_real
#check @CriticalTrees.Probability.iid_unique_exception_bound
#check @CriticalTrees.Law.sizeLaw_maxDegree_le
