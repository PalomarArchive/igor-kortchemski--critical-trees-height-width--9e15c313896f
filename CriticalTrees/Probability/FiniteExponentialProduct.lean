module

public import CriticalTrees.Probability.FiniteExponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Exact change of measure for sums of finite exponential families -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace CriticalTrees.Probability

theorem finiteExponentialLaw_change_atom {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) (i : α) :
    (finiteWeightLaw w hw i).toReal =
      (finiteExpPartition w x θ / ∑ j, (w j : ℝ)) * Real.exp (-θ * x i) *
        (finiteExponentialLaw w hw x θ i).toReal := by
  rw [finiteWeightLaw_apply_toReal, finiteExponentialLaw_atom]
  have hZ := ne_of_gt (finiteExpPartition_pos w hw x θ)
  rw [neg_mul, Real.exp_neg]
  field_simp

theorem finiteExponentialLaw_change_product {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ)
    (n : ℕ) (ω : Fin n → α) :
    (∏ i, (finiteWeightLaw w hw (ω i)).toReal) =
      (finiteExpPartition w x θ / ∑ j, (w j : ℝ)) ^ n *
        Real.exp (-θ * ∑ i, x (ω i)) *
        ∏ i, (finiteExponentialLaw w hw x θ (ω i)).toReal := by
  simp_rw [finiteExponentialLaw_change_atom w hw x θ]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, ← Finset.mul_sum]

theorem finite_iid_event_real {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (n : ℕ) (s : Set (Fin n → α)) :
    (Measure.pi (fun _ : Fin n => p.toMeasure)).real s =
      ∑ ω ∈ s.toFinite.toFinset, ∏ i, (p (ω i)).toReal := by
  classical
  have h := sum_measureReal_singleton
    (μ := Measure.pi (fun _ : Fin n => p.toMeasure)) s.toFinite.toFinset
  simp only [Set.Finite.coe_toFinset, measureReal_def, Measure.pi_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.toReal_prod] at h
  exact h.symm

theorem finiteExponentialLaw_change_sum {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ)
    (n : ℕ) (k : ℝ) :
    (Measure.pi (fun _ : Fin n => (finiteWeightLaw w hw).toMeasure)).real
        {ω | ∑ i, x (ω i) = k} =
      (finiteExpPartition w x θ / ∑ j, (w j : ℝ)) ^ n * Real.exp (-θ * k) *
        (Measure.pi (fun _ : Fin n => (finiteExponentialLaw w hw x θ).toMeasure)).real
          {ω | ∑ i, x (ω i) = k} := by
  classical
  rw [finite_iid_event_real, finite_iid_event_real, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  have hk : ∑ i, x (ω i) = k := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hω
  rw [finiteExponentialLaw_change_product, hk]

theorem iid_map_integer_sum_real {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (x : α → ℤ) (n : ℕ) (k : ℤ) :
    (Measure.pi (fun _ : Fin n => (p.map x).toMeasure)).real {ω | ∑ i, ω i = k} =
      (Measure.pi (fun _ : Fin n => p.toMeasure)).real {ω | ∑ i, x (ω i) = k} := by
  have hx : Measurable x := measurable_of_countable _
  have heq := Measure.pi_map_pi (μ := fun _ : Fin n => p.toMeasure)
    (f := fun _ : Fin n => x) (fun _ => hx.aemeasurable)
  simp_rw [PMF.toMeasure_map x p hx] at heq
  rw [measureReal_def, ← heq, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  rfl

/-- Exact exponential change of measure on the actual integer iid sum law. -/
theorem finiteExponentialLaw_change_integer_sum {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℤ) (θ : ℝ)
    (n : ℕ) (k : ℤ) :
    (Measure.pi (fun _ : Fin n => ((finiteWeightLaw w hw).map x).toMeasure)).real
        {ω | ∑ i, ω i = k} =
      (finiteExpPartition w (fun i => (x i : ℝ)) θ / ∑ j, (w j : ℝ)) ^ n *
        Real.exp (-θ * k) *
        (Measure.pi (fun _ : Fin n =>
          ((finiteExponentialLaw w hw (fun i => (x i : ℝ)) θ).map x).toMeasure)).real
          {ω | ∑ i, ω i = k} := by
  rw [iid_map_integer_sum_real, iid_map_integer_sum_real]
  have hs : {ω : Fin n → α | ∑ i, (x (ω i) : ℝ) = (k : ℝ)} =
      {ω | ∑ i, x (ω i) = k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Int.cast_sum, Int.cast_inj]
  simpa only [hs] using finiteExponentialLaw_change_sum w hw (fun i => (x i : ℝ)) θ n k

end CriticalTrees.Probability
