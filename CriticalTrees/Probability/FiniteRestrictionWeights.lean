module

public import CriticalTrees.Probability.FiniteWeights

/-! # Restriction laws represented by finite unnormalized weights -/

@[expose] public section

open scoped BigOperators ENNReal NNReal Classical

namespace CriticalTrees.Probability

theorem tsum_indicator_eq_finite_weights {α β : Type*} [Fintype α]
    (p : PMF β) (s : Set β) (w : α → ℝ≥0) (f : α → β)
    (hweights : ∀ b, s.indicator p b = ∑ i, if b = f i then (w i : ℝ≥0∞) else 0) :
    (∑' b, s.indicator p b) = ((∑ i, w i : ℝ≥0) : ℝ≥0∞) := by
  calc
    _ = ∑' b, ∑ i, if b = f i then (w i : ℝ≥0∞) else 0 := tsum_congr hweights
    _ = ∑' b, ∑' i, if b = f i then (w i : ℝ≥0∞) else 0 := by
      simp only [tsum_fintype]
    _ = ∑' i, ∑' b, if b = f i then (w i : ℝ≥0∞) else 0 := ENNReal.tsum_comm
    _ = ∑' i, (w i : ℝ≥0∞) := by
      apply tsum_congr
      intro i
      exact tsum_ite_eq (f i) (fun _ => (w i : ℝ≥0∞))
    _ = _ := by rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]

/-- Exact unnormalized fibre weights determine the actual filtered law.
Repeated images of the finite map are allowed and their weights are added. -/
theorem filter_eq_map_finiteWeightLaw {α β : Type*} [Fintype α]
    (p : PMF β) (s : Set β) (h : ∃ b ∈ s, b ∈ p.support)
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (f : α → β)
    (hweights : ∀ b, s.indicator p b = ∑ i, if b = f i then (w i : ℝ≥0∞) else 0) :
    p.filter s h = (finiteWeightLaw w hw).map f := by
  have htotal := tsum_indicator_eq_finite_weights p s w f hweights
  apply PMF.ext
  intro b
  rw [PMF.filter_apply, htotal, PMF.map_apply, tsum_fintype]
  simp_rw [finiteWeightLaw_apply, div_eq_mul_inv]
  rw [hweights b, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hbi : b = f i <;> simp [hbi]

end CriticalTrees.Probability
