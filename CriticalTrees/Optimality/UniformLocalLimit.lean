module

public import CriticalTrees.Probability.ScaledCharacteristicEstimate
public import CriticalTrees.Probability.LocalLimitIntegral

/-! # Uniform quantitative lattice local limit theorem

This is the corrected form of source `lem:local`: both the standard deviation
in the lattice scaling and the Gaussian density normalization are present.
The original incorrectly normalized source statement remains recorded in the
coverage report. Constants are chosen before the integer-valued law.
-/

@[expose] public section

open MeasureTheory
open CriticalTrees.Probability
open scoped BigOperators

namespace CriticalTrees.Optimality

theorem uniform_local_limit (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (_hγhalf : γ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ p : PMF ℤ,
      Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure →
      γ < (p (-1)).toReal → γ < (p 0).toReal →
      (∫ z : ℤ, (z : ℝ) ^ 2 ∂p.toMeasure) < α →
      (∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure) < β →
      let mean := ∫ z : ℤ, (z : ℝ) ∂p.toMeasure
      let σ := Real.sqrt (∫ z : ℤ, ((z : ℝ) - mean) ^ 2 ∂p.toMeasure)
      ∀ n : ℕ, N < n → ∀ k : ℤ,
        |σ * Real.sqrt (n : ℝ) *
          ((Measure.pi (fun _ : Fin n => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal -
          (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(((k : ℝ) - (n : ℝ) * mean) / (σ * Real.sqrt (n : ℝ))) ^ 2 / 2)| ≤
          C / Real.sqrt (n : ℝ) := by
  obtain ⟨c, hc, B, hB, D, hD, hbound⟩ :=
    exists_uniform_scaled_characteristic_estimate hα hβ hγ
  let s : ℝ := Real.sqrt (γ / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let K : ℝ := (1 / (2 * Real.pi)) *
    (B * gaussianWeightedMoment c 3 + D * gaussianWeightedMoment c 4 +
      (Real.pi * s)⁻¹ * gaussianWeightedMoment (1 / 2) 1)
  have hK : 0 ≤ K := by
    have h3g := gaussianWeightedMoment_nonneg c 3
    have h4g := gaussianWeightedMoment_nonneg c 4
    have h1g := gaussianWeightedMoment_nonneg (1 / 2) 1
    dsimp [K]
    positivity
  refine ⟨K + 1, by linarith, 1, ?_⟩
  intro p h3 ha hb hsecond hthird
  dsimp only
  intro n hn k
  have hvar : γ / 2 ≤ integerVariance p :=
    centered_sq_lower_bound_of_adjacent_atoms p (integerMean p) γ
      (integrable_intCast_of_abs_cube h3) (integrable_intCast_sq_of_abs_cube h3)
      hγ.le ha.le hb.le
  have hσ : s ≤ Real.sqrt (integerVariance p) := Real.sqrt_le_sqrt hvar
  have h := scaled_local_error_le_constant p (show 1 ≤ n by omega) k hs hσ hB hD hc
    (by simpa only [neg_div, neg_mul] using
      hbound p h3 ha.le hb.le hsecond.le hthird.le n (show 2 ≤ n by omega))
  change _ ≤ K / Real.sqrt (n : ℝ) at h
  apply h.trans
  gcongr
  linarith

end CriticalTrees.Optimality
