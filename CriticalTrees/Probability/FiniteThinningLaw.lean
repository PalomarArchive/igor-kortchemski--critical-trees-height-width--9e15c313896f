module

public import CriticalTrees.Probability.FiniteThinningWeights
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.ENNReal.BigOperators

/-! # A finite joint law from explicit conditional coin weights -/

@[expose] public section

open scoped BigOperators NNReal ENNReal Classical

namespace CriticalTrees.Probability

def coinFactor (q : ℝ≥0) (b : Bool) : ℝ≥0 := if b then q else 1 - q

theorem sum_coinFactor (q : ℝ≥0) (hq : q ≤ 1) : (∑ b : Bool, coinFactor q b) = 1 := by
  simpa only [Fintype.sum_bool, coinFactor, Bool.false_eq_true, ite_false, ite_true]
    using add_tsub_cancel_of_le hq

def coinProduct {α : Type*} {L : ℕ} (θ : Fin L → α → ℝ≥0)
    (x : α) (b : Fin L → Bool) : ℝ≥0 := ∏ j, coinFactor (θ j x) (b j)

theorem sum_coinProduct {α : Type*} {L : ℕ} (θ : Fin L → α → ℝ≥0)
    (hθ : ∀ j x, θ j x ≤ 1) (x : α) :
    (∑ b : Fin L → Bool, coinProduct θ x b) = 1 := by
  unfold coinProduct
  rw [← Fintype.prod_sum]
  simp only [sum_coinFactor _ (hθ _ _), Finset.prod_const_one]

noncomputable def jointCoinWeight {α : Type*} [Fintype α] {L : ℕ}
    (θ : Fin L → α → ℝ≥0) (z : α × (Fin L → Bool)) : ℝ≥0 :=
  coinProduct θ z.1 z.2 / Fintype.card α

theorem sum_jointCoinWeight {α : Type*} [Fintype α] [Nonempty α] {L : ℕ}
    (θ : Fin L → α → ℝ≥0) (hθ : ∀ j x, θ j x ≤ 1) :
    (∑ z : α × (Fin L → Bool), jointCoinWeight θ z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [jointCoinWeight, div_eq_mul_inv, ← Finset.sum_mul, sum_coinProduct θ hθ,
    one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne')

noncomputable def jointCoinPMF {α : Type*} [Fintype α] [Nonempty α] {L : ℕ}
    (θ : Fin L → α → ℝ≥0) (hθ : ∀ j x, θ j x ≤ 1) : PMF (α × (Fin L → Bool)) :=
  PMF.ofFintype (fun z => (jointCoinWeight θ z : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, sum_jointCoinWeight θ hθ, ENNReal.coe_one])

end CriticalTrees.Probability
