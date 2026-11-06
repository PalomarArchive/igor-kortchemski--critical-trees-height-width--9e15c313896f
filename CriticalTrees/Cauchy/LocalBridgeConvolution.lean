module

public import CriticalTrees.Cauchy.WalkConcentration
public import CriticalTrees.Cauchy.LocalBridgeBlockEstimate
import Mathlib.Tactic

/-! # Convolution estimates for a bridge split into two blocks -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace CriticalTrees.Cauchy

private theorem product_sum_left_le {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (ν : Measure α) (ρ : Measure β) [SFinite ρ]
    (f : α → ℤ) (g : β → ℤ) (U : Set α) (z : ℤ) (Q : ℝ≥0∞)
    (hQ : ∀ k : ℤ, ρ {b | g b = k} ≤ Q) :
    ν.prod ρ {p | f p.1 + g p.2 = z ∧ p.1 ∈ U} ≤ Q * ν U := by
  rw [Measure.prod_apply (Set.to_countable _).measurableSet]
  calc
    _ ≤ ∫⁻ a, U.indicator (fun _ => Q) a ∂ν := by
      apply lintegral_mono
      intro a
      dsimp only
      by_cases ha : a ∈ U
      · rw [Set.indicator_of_mem ha]
        apply (measure_mono (show Prod.mk a ⁻¹' {p | f p.1 + g p.2 = z ∧ p.1 ∈ U} ⊆
          {b | g b = z - f a} from fun b hb => by dsimp at hb ⊢; omega)).trans (hQ _)
      · rw [Set.indicator_of_notMem ha]
        have he : Prod.mk a ⁻¹' {p | f p.1 + g p.2 = z ∧ p.1 ∈ U} = ∅ := by
          ext b
          simp [ha]
        rw [he, measure_empty]
    _ = Q * ν U := lintegral_indicator_const (Set.to_countable U).measurableSet Q

private theorem product_sum_right_le {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (ν : Measure α) (ρ : Measure β) [SFinite ν] [SFinite ρ]
    (f : α → ℤ) (g : β → ℤ) (V : Set β) (z : ℤ) (Q : ℝ≥0∞)
    (hQ : ∀ k : ℤ, ν {a | f a = k} ≤ Q) :
    ν.prod ρ {p | f p.1 + g p.2 = z ∧ p.2 ∈ V} ≤ Q * ρ V := by
  rw [Measure.prod_apply_symm (Set.to_countable _).measurableSet]
  calc
    _ ≤ ∫⁻ b, V.indicator (fun _ => Q) b ∂ρ := by
      apply lintegral_mono
      intro b
      dsimp only
      by_cases hb : b ∈ V
      · rw [Set.indicator_of_mem hb]
        apply (measure_mono (show (fun a => (a, b)) ⁻¹'
          {p | f p.1 + g p.2 = z ∧ p.2 ∈ V} ⊆ {a | f a = z - g b}
          from fun a ha => by dsimp at ha ⊢; omega)).trans (hQ _)
      · rw [Set.indicator_of_notMem hb]
        have he : (fun a => (a, b)) ⁻¹' {p | f p.1 + g p.2 = z ∧ p.2 ∈ V} = ∅ := by
          ext a
          simp [hb]
        rw [he, measure_empty]
    _ = Q * ρ V := lintegral_indicator_const (Set.to_countable V).measurableSet Q

/-- Concentration in one block multiplies the upper-tail probability of the
other block. Integer sums adding to `-1` force at least one sum to be `≥ -1`. -/
theorem product_bridge_bound {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (ν : Measure α) (ρ : Measure β) [SFinite ν] [SFinite ρ]
    (f : α → ℤ) (g : β → ℤ) (U : Set α) (V : Set β) (Qν Qρ : ℝ≥0∞)
    (hf : ∀ k : ℤ, ν {a | f a = k} ≤ Qν)
    (hg : ∀ k : ℤ, ρ {b | g b = k} ≤ Qρ) :
    ν.prod ρ {p | f p.1 + g p.2 = -1 ∧ p.1 ∈ U ∧ p.2 ∈ V} ≤
      Qρ * ν {a | -1 ≤ f a ∧ a ∈ U} + Qν * ρ {b | -1 ≤ g b ∧ b ∈ V} := by
  let U' : Set α := {a | -1 ≤ f a ∧ a ∈ U}
  let V' : Set β := {b | -1 ≤ g b ∧ b ∈ V}
  let A : Set (α × β) := {p | f p.1 + g p.2 = -1 ∧ p.1 ∈ U'}
  let B : Set (α × β) := {p | f p.1 + g p.2 = -1 ∧ p.2 ∈ V'}
  have hsub : {p | f p.1 + g p.2 = -1 ∧ p.1 ∈ U ∧ p.2 ∈ V} ⊆ A ∪ B := by
    intro p hp
    by_cases h : -1 ≤ f p.1
    · exact Or.inl ⟨hp.1, h, hp.2.1⟩
    · exact Or.inr ⟨hp.1, by have hh := hp.1; omega, hp.2.2⟩
  exact (measure_mono hsub).trans ((measure_union_le A B).trans
    (add_le_add (product_sum_left_le ν ρ f g U' (-1) Qρ hg)
      (product_sum_right_le ν ρ f g V' (-1) Qν hf)))

/-- Reindex the split iid sample as one sample, retaining the genuine product law. -/
theorem measurePreserving_join_blocks (μ : PMF ℕ) (m l : ℕ) :
    MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin l => ℕ)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + l) => ℕ) finSumFinEquiv))
      ((Measure.pi fun _ : Fin m => μ.toMeasure).prod (Measure.pi fun _ : Fin l => μ.toMeasure))
      (Measure.pi fun _ : Fin (m + l) => μ.toMeasure) := by
  exact (measurePreserving_piCongrLeft (fun _ : Fin (m + l) => μ.toMeasure) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin l => μ.toMeasure))

end CriticalTrees.Cauchy
