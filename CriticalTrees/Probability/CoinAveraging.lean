module

public import CriticalTrees.Probability.FiniteThinningLaw

/-! # Both outcomes of a balanced finite thinning step -/

@[expose] public section

open scoped BigOperators NNReal Classical

namespace CriticalTrees.Probability

theorem sum_coinFactor_of_balance {α : Type*} (F : Finset α)
    (θ : α → ℝ≥0) (r : ℝ≥0) (hθ : ∀ x ∈ F, θ x ≤ 1)
    (hbal : (∑ x ∈ F, θ x) = r * F.card) (b : Bool) :
    (∑ x ∈ F, coinFactor (θ x) b) = coinFactor r b * F.card := by
  cases b
  · simp only [coinFactor, Bool.false_eq_true, ite_false]
    rw [Finset.sum_tsub_distrib F hθ, hbal, tsub_mul, one_mul]
    simp
  · simpa only [coinFactor, ite_true] using hbal

end CriticalTrees.Probability
