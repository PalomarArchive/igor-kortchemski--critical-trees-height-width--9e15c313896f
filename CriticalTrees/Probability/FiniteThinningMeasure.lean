module

public import CriticalTrees.Probability.FiniteThinningMarginals
public import CriticalTrees.Probability.BernoulliBlocks
public import Mathlib.Probability.Distributions.Uniform

/-! # The uniform first marginal and genuine iid coin marginal -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal ENNReal Classical

namespace CriticalTrees.Probability

variable {α : Type*} [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] {L : ℕ}

theorem map_jointCoinPMF_fst (θ : Fin L → α → ℝ≥0) (hθ : ∀ j x, θ j x ≤ 1) :
    Measure.map Prod.fst (jointCoinPMF θ hθ).toMeasure =
      Measure.uniformOfFinset Finset.univ := by
  rw [PMF.toMeasure_map Prod.fst _ measurable_fst]
  apply Measure.ext_of_singleton
  intro x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    jointCoinPMF_fst_atom, Measure.uniformOfFinset_apply_singleton]
  simp

theorem pmf_bool_coinFactor (coin : PMF Bool) (b : Bool) :
    (coinFactor (coin true).toNNReal b : ℝ≥0∞) = coin b := by
  have hsum : coin true + coin false = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using coin.tsum_coe
  cases b
  · simp only [coinFactor, Bool.false_eq_true, ite_false]
    have hf : coin false = 1 - coin true := by
      rw [← hsum]
      exact (ENNReal.add_sub_cancel_left (coin.apply_ne_top true)).symm
    rw [hf, ← ENNReal.toNNReal_one, ← ENNReal.toNNReal_sub (coin.apply_ne_top true)]
    exact ENNReal.coe_toNNReal (by exact (tsub_le_self.trans_lt ENNReal.one_lt_top).ne)
  · simp only [coinFactor, ite_true]
    exact ENNReal.coe_toNNReal (coin.apply_ne_top true)

omit [MeasurableSingletonClass α] in
theorem map_jointCoinPMF_snd (θ : Fin L → α → ℝ≥0) (hθ : ∀ j x, θ j x ≤ 1)
    (coin : PMF Bool)
    (havg : ∀ b : Fin L → Bool,
      (∑ x : α, coinProduct θ x b) = (Fintype.card α : ℝ≥0) *
        ∏ j : Fin L, coinFactor (coin true).toNNReal (b j)) :
    Measure.map Prod.snd (jointCoinPMF θ hθ).toMeasure = boolBlockLaw coin L := by
  rw [PMF.toMeasure_map Prod.snd _ measurable_snd]
  apply Measure.ext_of_singleton
  intro b
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), jointCoinPMF_snd_atom,
    havg b]
  have hcard : (Fintype.card α : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne'
  rw [mul_div_cancel_left₀ _ hcard, ENNReal.ofNNReal_finsetProd]
  simp only [pmf_bool_coinFactor]
  rw [boolBlockLaw, Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end CriticalTrees.Probability
