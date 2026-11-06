module

public import CriticalTrees.Cauchy.LocalMass
public import CriticalTrees.Cauchy.ScaleBridges
public import CriticalTrees.Cauchy.InverseBounds
public import CriticalTrees.Cauchy.InverseLogLimit

/-! # Source survival lemmas under the explicit local-Cauchy mass assumption

These are specializations of the proved general critical-law results. Ratio
slow variation is sufficient here; the further Karamata conclusions remain
separate obligations. The second lemma retains the corrected positive index.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

theorem local_survival_ratio_bound (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (L : ℝ → ℝ) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (1 / (1 - ell μ (survival μ n))) *
        (ell μ (survival μ n) / ell μ (survival μ (n + 1))) ≤
          1 + C * ell μ (survival μ n) := by
  obtain ⟨C, hC, hb⟩ := exists_survival_ratio_bound μ hm (nonunary_of_local_mass μ L hL hmass)
  exact ⟨C, hC, fun n _ => hb n⟩

theorem local_inverse_survival_bounds (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (L : ℝ → ℝ) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) < survivalScale μ (survival μ n) ∧
      survivalScale μ (survival μ n) <
        (n : ℝ) - C * Real.log (inverseSurvivalScale μ n) :=
  inverse_survival_bounds μ hm (nonunary_of_local_mass μ L hL hmass)

theorem local_inverse_log_div_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (L : ℝ → ℝ) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ)^2) :
    Tendsto (fun n : ℕ => Real.log (inverseSurvivalScale μ n) / (n : ℝ)) atTop (𝓝 0) :=
  inverse_log_div_tendsto_zero μ hm (nonunary_of_local_mass μ L hL hmass)

end CriticalTrees.Cauchy
