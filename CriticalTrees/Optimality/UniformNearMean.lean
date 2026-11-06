module

public import CriticalTrees.Optimality.UniformLocalLimit
public import CriticalTrees.Probability.GaussianCenterEstimate

/-! # A uniform near-mean consequence of the quantitative lattice LLT -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators

namespace CriticalTrees.Optimality

theorem uniform_local_limit_near_center (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ p : PMF ℤ,
      Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure →
      γ < (p (-1)).toReal → γ < (p 0).toReal →
      (∫ z : ℤ, (z : ℝ) ^ 2 ∂p.toMeasure) < α →
      (∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure) < β →
      ∀ R : ℝ, 0 ≤ R → ∀ n : ℕ, N < n → ∀ k : ℤ,
      |(k : ℝ) - (n : ℝ) * integerMean p| ≤ R →
      |Real.sqrt (integerVariance p) * Real.sqrt (n : ℝ) *
          ((Measure.pi (fun _ : Fin n => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal -
          (Real.sqrt (2 * Real.pi))⁻¹| ≤
        C / Real.sqrt (n : ℝ) + (Real.sqrt (2 * Real.pi))⁻¹ *
          ((R / (Real.sqrt (γ / 2) * Real.sqrt (n : ℝ))) ^ 2 / 2) := by
  obtain ⟨C, hC, N, hllt⟩ := uniform_local_limit α β γ hα hβ hγ hγhalf
  refine ⟨C, hC, N + 1, ?_⟩
  intro p h3 hminus hzero hsecond hthird R hR n hn k hk
  have hvar : γ / 2 ≤ integerVariance p :=
    centered_sq_lower_bound_of_adjacent_atoms p (integerMean p) γ
      (integrable_intCast_of_abs_cube h3) (integrable_intCast_sq_of_abs_cube h3)
      hγ.le hminus.le hzero.le
  have hσ₀ : 0 < Real.sqrt (γ / 2) := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  apply abs_scaled_mass_sub_center_le hσ₀ (Real.sqrt_le_sqrt hvar) ht hR
    (by positivity) hk
  simpa only [integerMean, integerVariance, neg_div] using
    hllt p h3 hminus hzero hsecond hthird n (by omega) k

end CriticalTrees.Optimality
