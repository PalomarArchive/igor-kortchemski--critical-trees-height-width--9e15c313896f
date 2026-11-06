module

public import CriticalTrees.Probability.FiniteWeights
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Actual exponential tilts of a finite weighted law -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace CriticalTrees.Probability

noncomputable def finiteExponentialWeights {α : Type*} (w : α → ℝ≥0)
    (x : α → ℝ) (θ : ℝ) (i : α) : ℝ≥0 :=
  w i * ⟨Real.exp (θ * x i), (Real.exp_pos _).le⟩

theorem finiteExponential_sum_ne_zero {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) :
    ∑ i, finiteExponentialWeights w x θ i ≠ 0 := by
  intro hz
  apply hw
  apply Finset.sum_eq_zero
  intro i hi
  have he : finiteExponentialWeights w x θ i = 0 :=
    (Finset.sum_eq_zero_iff.mp hz) i hi
  have hpos : (⟨Real.exp (θ * x i), (Real.exp_pos _).le⟩ : ℝ≥0) ≠ 0 := by
    intro heq
    have hreal := congrArg (fun y : ℝ≥0 => (y : ℝ)) heq
    exact (Real.exp_ne_zero _) hreal
  exact (mul_eq_zero.mp he).resolve_right hpos

noncomputable def finiteExponentialLaw {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) : PMF α :=
  finiteWeightLaw (finiteExponentialWeights w x θ) (finiteExponential_sum_ne_zero w hw x θ)

noncomputable def finiteExpPartition {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (θ : ℝ) : ℝ :=
  ∑ i, (w i : ℝ) * Real.exp (θ * x i)

theorem finiteExpPartition_pos {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) :
    0 < finiteExpPartition w x θ := by
  have h : (0 : ℝ≥0) < ∑ i, finiteExponentialWeights w x θ i :=
    pos_iff_ne_zero.mpr (finiteExponential_sum_ne_zero w hw x θ)
  have hreal : (0 : ℝ) < ∑ i, (finiteExponentialWeights w x θ i : ℝ) := by
    exact_mod_cast h
  change 0 < ∑ i, (w i : ℝ) * Real.exp (θ * x i) at hreal
  exact hreal

theorem finiteExponentialLaw_atom {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) (i : α) :
    (finiteExponentialLaw w hw x θ i).toReal =
      (w i : ℝ) * Real.exp (θ * x i) / finiteExpPartition w x θ := by
  rw [finiteExponentialLaw, finiteWeightLaw_apply_toReal]
  rfl

theorem integral_finiteExponentialLaw {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) (f : α → ℝ) :
    (∫ i, f i ∂(finiteExponentialLaw w hw x θ).toMeasure) =
      (∑ i, (w i : ℝ) * Real.exp (θ * x i) * f i) / finiteExpPartition w x θ := by
  rw [finiteExponentialLaw, integral_finiteWeightLaw]
  rfl

end CriticalTrees.Probability
