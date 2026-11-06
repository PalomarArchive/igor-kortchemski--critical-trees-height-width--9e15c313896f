module

public import CriticalTrees.Tree.FoataFuchs.SamplingCoinWeights
public import CriticalTrees.Probability.CoinAveraging
public import CriticalTrees.Probability.AdaptedProducts

/-! # The actual thinning has the full iid coin product marginal -/

@[expose] public section

open scoped ENNReal NNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n L : ℕ}

theorem observedHeadWeight_product_average (d : Fin n → ℕ) (hd : ValidDegree d)
    (K : ℕ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
    (hL : L ≤ n - 1) (hLδ : (L : ℝ) ≤ δ * n) (r : ℝ≥0)
    (hr : (r : ℝ) ≤ 1 - β / (1 - δ) - δ * K / (1 - δ))
    (b : Fin L → Bool) :
    (∑ w : WordSpace d, Probability.coinProduct (observedHeadWeight d K hL r) w b) =
      (Fintype.card (WordSpace d) : ℝ≥0) *
        ∏ j : Fin L, Probability.coinFactor r (b j) := by
  unfold Probability.coinProduct
  apply Probability.sum_prod_of_fiber_averages L
    (fun j => Fin j.val → Fin n)
    (fun j => wordObservation d j.val (by omega))
    (fun j w => Probability.coinFactor (observedHeadWeight d K hL r j w) (b j))
    (fun j => Probability.coinFactor r (b j))
  · intro j a
    apply Probability.sum_coinFactor_of_balance
    · intro w _
      exact observedHeadWeight_le_one d hd K β δ hβ hδ hδ1 hmass hL hLδ r hr j w
    · exact observedHeadWeight_balance d hd K β δ hβ hδ hδ1 hmass hL hLδ r hr j a
  · intro i j hij x y hxy
    rw [observedHeadWeight_adapted d K hL r i j hij x y hxy]

theorem observedHeadWeight_eq_zero_of_not_good (d : Fin n → ℕ) (K : ℕ)
    (hL : L ≤ n - 1) (r : ℝ≥0) (j : Fin L) (w : WordSpace d)
    (hbad : ¬ GoodPosition d K w (initialWordIndex hL j)) :
    observedHeadWeight d K hL r j w = 0 := by
  simp only [observedHeadWeight, Probability.thinnedHeadWeight, hbad, ite_false]

end CriticalTrees.FoataFuchs
