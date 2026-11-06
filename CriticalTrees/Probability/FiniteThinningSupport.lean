module

public import CriticalTrees.Probability.FiniteThinningMeasure

/-! # Heads can only occur at the permitted points of the first marginal -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal ENNReal Classical

namespace CriticalTrees.Probability

variable {α : Type*} [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] {L : ℕ}

theorem jointCoinPMF_head_support (θ : Fin L → α → ℝ≥0) (hθ : ∀ j x, θ j x ≤ 1)
    (P : Fin L → α → Prop) (hzero : ∀ j x, ¬ P j x → θ j x = 0) :
    ∀ᵐ z ∂(jointCoinPMF θ hθ).toMeasure, ∀ j : Fin L, z.2 j = true → P j z.1 := by
  apply ae_iff_of_countable.mpr
  intro z hz j hj
  by_contra hbad
  apply hz
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (jointCoinWeight θ z : ℝ≥0∞) = 0
  have hfactor : coinFactor (θ j z.1) (z.2 j) = 0 := by
    simp only [hj, coinFactor, ite_true, hzero j z.1 hbad]
  have hprod : coinProduct θ z.1 z.2 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hfactor
  simp only [jointCoinWeight, hprod, zero_div, ENNReal.coe_zero]

end CriticalTrees.Probability
