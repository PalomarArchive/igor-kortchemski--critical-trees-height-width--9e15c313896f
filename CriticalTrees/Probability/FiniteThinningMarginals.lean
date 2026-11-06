module

public import CriticalTrees.Probability.FiniteThinningLaw

/-! # Marginals of the finite conditional-coin joint law -/

@[expose] public section

open scoped BigOperators NNReal ENNReal Classical

namespace CriticalTrees.Probability

variable {α : Type*} [Fintype α] [Nonempty α] {L : ℕ}

theorem jointCoinPMF_fst_atom (θ : Fin L → α → ℝ≥0) (hθ : ∀ j x, θ j x ≤ 1)
    (x : α) : (jointCoinPMF θ hθ).map Prod.fst x = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have hsum : (jointCoinPMF θ hθ).map Prod.fst x =
      ∑ b : Fin L → Bool, (jointCoinWeight θ (x, b) : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [jointCoinPMF, PMF.ofFintype_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
  rw [hsum, ← ENNReal.ofNNReal_finsetSum]
  simp only [jointCoinWeight, div_eq_mul_inv, ← Finset.sum_mul, sum_coinProduct θ hθ, one_mul]
  rw [ENNReal.coe_inv (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne')]
  simp

theorem jointCoinPMF_snd_atom (θ : Fin L → α → ℝ≥0) (hθ : ∀ j x, θ j x ≤ 1)
    (b : Fin L → Bool) : (jointCoinPMF θ hθ).map Prod.snd b =
      (((∑ x : α, coinProduct θ x b) / Fintype.card α : ℝ≥0) : ℝ≥0∞) := by
  have hsum : (jointCoinPMF θ hθ).map Prod.snd b =
      ∑ x : α, (jointCoinWeight θ (x, b) : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [jointCoinPMF, PMF.ofFintype_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single b]
    · exact ite_eq_left rfl
    · intro y _ hy
      exact ite_eq_right hy.symm
    · simp
  rw [hsum, ← ENNReal.ofNNReal_finsetSum]
  simp only [jointCoinWeight, div_eq_mul_inv, Finset.sum_mul]

end CriticalTrees.Probability
