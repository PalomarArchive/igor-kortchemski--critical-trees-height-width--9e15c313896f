module

import CriticalTrees
open MeasureTheory
open scoped ENNReal BigOperators
set_option pp.funBinderTypes true
example : (∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → γ < 1/2 →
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
          ≤ C/Real.sqrt (n:ℝ)) := by
  intro α β γ hα hβ hγ hhalf
  exact CriticalTrees.Optimality.uniform_local_limit α β γ hα hβ hγ hhalf

#check @CriticalTrees.Optimality.uniform_local_limit
#check @CriticalTrees.Probability.exists_uniform_scaled_characteristic_estimate
#check @CriticalTrees.Probability.scaled_characteristic_estimate
#check @CriticalTrees.Probability.scaled_local_error_le_constant
#check @CriticalTrees.Probability.iid_sum_fourier
#print CriticalTrees.Probability.integerMean
#print CriticalTrees.Probability.integerVariance
#print CriticalTrees.Probability.integerCentralThird
