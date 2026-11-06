module

public import CriticalTrees.Cauchy.LocalBridgeNoLarge
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Marking a large bridge increment -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- The mass of the only offspring count that can complete the sample to a
bridge, retained only when its increment exceeds `y`. -/
noncomputable def bridgeCompletionWeight (μ : PMF ℕ) (m : ℕ) (y : ℝ)
    (ω : Fin m → ℕ) : ℝ :=
  if ∑ i, ω i ≤ m ∧ y < ((m - ∑ i, ω i : ℕ) : ℝ) - 1 then
    (μ (m - ∑ i, ω i)).toReal else 0

/-- Mark a specified increment and retain any measurable event of the other
coordinates. This is the finite-product identity behind blueprint (13). -/
theorem marked_bridge_measure (μ : PMF ℕ) (m : ℕ) (y : ℝ)
    (A : Set (Fin m → ℕ)) (i : Fin (m + 1)) :
    ((Measure.pi fun _ : Fin (m + 1) => μ.toMeasure)
      {ω | ω ∈ countBridges (m + 1) ∧ y < (ω i : ℝ) - 1 ∧
        (fun j : Fin m => ω (i.succAbove j)) ∈ A}).toReal =
      ∫ ω : Fin m → ℕ, A.indicator (bridgeCompletionWeight μ m y) ω
        ∂(Measure.pi fun _ : Fin m => μ.toMeasure) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ) i
  let E : Set (ℕ × (Fin m → ℕ)) :=
    {p | p.1 + ∑ j, p.2 j = m ∧ y < (p.1 : ℝ) - 1 ∧ p.2 ∈ A}
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ.toMeasure) i
  have heq : {ω | ω ∈ countBridges (m + 1) ∧ y < (ω i : ℝ) - 1 ∧
      (fun j : Fin m => ω (i.succAbove j)) ∈ A} = e ⁻¹' E := by
    ext ω
    change ((∑ j, ω j) + 1 = m + 1 ∧ _) ↔ (ω i + ∑ j : Fin m, ω (i.succAbove j) = m ∧ _)
    rw [Fin.sum_univ_succAbove ω i, Nat.add_right_cancel_iff]
    rfl
  have hmeasure : (Measure.pi fun _ : Fin (m + 1) => μ.toMeasure) (e ⁻¹' E) =
      (μ.toMeasure.prod (Measure.pi fun _ : Fin m => μ.toMeasure)) E := by
    rw [← hp.map_eq, Measure.map_apply hp.measurable (Set.to_countable E).measurableSet]
  rw [heq, hmeasure]
  change (μ.toMeasure.prod (Measure.pi fun _ : Fin m => μ.toMeasure)).real E = _
  rw [← integral_indicator_one (μ := μ.toMeasure.prod (Measure.pi fun _ : Fin m => μ.toMeasure))
    (Set.to_countable E).measurableSet]
  have hI : Integrable (E.indicator (fun _ => (1 : ℝ)))
      (μ.toMeasure.prod (Measure.pi fun _ : Fin m => μ.toMeasure)) :=
    (integrable_const 1).indicator (Set.to_countable E).measurableSet
  rw [show (1 : ℕ × (Fin m → ℕ) → ℝ) = (fun _ => 1) from rfl]
  rw [integral_prod_symm _ hI]
  congr 1
  funext ω
  by_cases hω : ∑ j, ω j ≤ m ∧ y < ((m - ∑ j, ω j : ℕ) : ℝ) - 1 ∧ ω ∈ A
  · have hfun : (fun a : ℕ => E.indicator (fun _ => (1 : ℝ)) (a, ω)) =
        ({m - ∑ j, ω j} : Set ℕ).indicator (fun _ => (1 : ℝ)) := by
      funext a
      have hiff : (a, ω) ∈ E ↔ a = m - ∑ j, ω j := by
        change (a + ∑ j, ω j = m ∧ y < (a : ℝ) - 1 ∧ ω ∈ A) ↔ _
        constructor
        · intro h
          omega
        · intro h
          subst a
          exact ⟨by omega, hω.2⟩
      simp only [Set.indicator, hiff, mem_singleton_iff]
    rw [hfun]
    rw [show (fun _ : ℕ => (1 : ℝ)) = (1 : ℕ → ℝ) from rfl]
    change (∫ a : ℕ, ({m - ∑ j, ω j} : Set ℕ).indicator 1 a ∂μ.toMeasure) = _
    rw [integral_indicator_one (measurableSet_singleton _)]
    change (μ.toMeasure {m - ∑ j, ω j}).toReal = _
    rw [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    rw [Set.indicator_of_mem hω.2.2, bridgeCompletionWeight, ite_eq_left ⟨hω.1, hω.2.1⟩]
  · have hempty : (fun a : ℕ => E.indicator (fun _ => (1 : ℝ)) (a, ω)) = 0 := by
      funext a
      have hnot : (a, ω) ∉ E := by
        intro h
        change a + ∑ j, ω j = m ∧ y < (a : ℝ) - 1 ∧ ω ∈ A at h
        have he : a = m - ∑ j, ω j := by omega
        apply hω
        exact ⟨by omega, by simpa only [← he] using h.2⟩
      exact Set.indicator_of_notMem hnot _
    rw [hempty]
    rw [show (0 : ℕ → ℝ) = (fun _ => 0) from rfl]
    change (∫ _a : ℕ, (0 : ℝ) ∂μ.toMeasure) = _
    rw [integral_zero]
    symm
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA, bridgeCompletionWeight, ite_eq_right]
      intro h
      exact hω ⟨h.1, h.2, hA⟩
    · exact Set.indicator_of_notMem hA _

end CriticalTrees.Cauchy
