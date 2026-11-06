module

public import CriticalTrees.Tree.FoataFuchs.SamplingCoinProduct
public import CriticalTrees.Probability.FiniteThinningSupport

/-! # A genuine coupling of the actual word with independent biased coins -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem exists_goodPosition_coin_coupling (d : Fin n → ℕ) (hd : ValidDegree d)
    (K : ℕ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
    (L : ℕ) (hL : L ≤ n - 1) (hLδ : (L : ℝ) ≤ δ * n) (coin : PMF Bool)
    (hcoin : (coin true).toReal ≤ 1 - β / (1 - δ) - δ * K / (1 - δ)) :
    ∃ ν : Measure (WordSpace d × (Fin L → Bool)), IsProbabilityMeasure ν ∧
      Measure.map Prod.fst ν = uniformWordLaw d ∧
      Measure.map Prod.snd ν = Probability.boolBlockLaw coin L ∧
      (∀ᵐ z ∂ν, ∀ j : Fin L, z.2 j = true →
        GoodPosition d K z.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL⟩) := by
  let : Nonempty (WordSpace d) := wordSpace_nonempty d hd
  let θ := observedHeadWeight d K hL (coin true).toNNReal
  have hr : ((coin true).toNNReal : ℝ) ≤ 1 - β / (1 - δ) - δ * K / (1 - δ) := hcoin
  have hθ : ∀ j w, θ j w ≤ 1 :=
    observedHeadWeight_le_one d hd K β δ hβ hδ hδ1 hmass hL hLδ _ hr
  refine ⟨(Probability.jointCoinPMF θ hθ).toMeasure, inferInstance, ?_, ?_, ?_⟩
  · exact Probability.map_jointCoinPMF_fst θ hθ
  · apply Probability.map_jointCoinPMF_snd θ hθ coin
    exact observedHeadWeight_product_average d hd K β δ hβ hδ hδ1 hmass hL hLδ _ hr
  · exact Probability.jointCoinPMF_head_support θ hθ
      (fun j w => GoodPosition d K w (initialWordIndex hL j))
      (observedHeadWeight_eq_zero_of_not_good d K hL _)

end CriticalTrees.FoataFuchs
