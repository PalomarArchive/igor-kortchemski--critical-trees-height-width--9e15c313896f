module

public import CriticalTrees.Probability.FiniteExponential
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Finite exponential-family moments and their actual variance -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace CriticalTrees.Probability

noncomputable def finiteExpMoment {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  ∑ i, (w i : ℝ) * Real.exp (θ * x i) * x i ^ k

noncomputable def finiteExpMean {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (θ : ℝ) : ℝ :=
  finiteExpMoment w x 1 θ / finiteExpPartition w x θ

noncomputable def finiteExpVariance {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (θ : ℝ) : ℝ :=
  finiteExpMoment w x 2 θ / finiteExpPartition w x θ - finiteExpMean w x θ ^ 2

@[simp] theorem finiteExpMoment_zero {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (θ : ℝ) :
    finiteExpMoment w x 0 θ = finiteExpPartition w x θ := by
  simp only [finiteExpMoment, pow_zero, mul_one, finiteExpPartition]

theorem hasDerivAt_finiteExpMoment {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (finiteExpMoment w x k) (finiteExpMoment w x (k + 1) θ) θ := by
  unfold finiteExpMoment
  apply HasDerivAt.fun_sum
  intro i hi
  convert ((((hasDerivAt_id θ).mul_const (x i)).exp).const_mul (w i : ℝ)).mul_const
    (x i ^ k) using 1 <;> simp only [id_eq, one_mul, pow_succ]
  all_goals ring

theorem hasDerivAt_finiteExpPartition {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (θ : ℝ) :
    HasDerivAt (finiteExpPartition w x) (finiteExpMoment w x 1 θ) θ := by
  have heq : finiteExpMoment w x 0 = finiteExpPartition w x :=
    funext (finiteExpMoment_zero w x)
  rw [← heq]
  exact hasDerivAt_finiteExpMoment w x 0 θ

theorem hasDerivAt_finiteExpFirstMoment {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (θ : ℝ) :
    HasDerivAt (finiteExpMoment w x 1) (finiteExpMoment w x 2 θ) θ :=
  hasDerivAt_finiteExpMoment w x 1 θ

theorem hasDerivAt_finiteExpMean {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) :
    HasDerivAt (finiteExpMean w x) (finiteExpVariance w x θ) θ := by
  have hZ := ne_of_gt (finiteExpPartition_pos w hw x θ)
  have h := (hasDerivAt_finiteExpFirstMoment w x θ).div
    (hasDerivAt_finiteExpPartition w x θ) hZ
  have heq : (finiteExpMoment w x 2 θ * finiteExpPartition w x θ -
      finiteExpMoment w x 1 θ * finiteExpMoment w x 1 θ) /
      finiteExpPartition w x θ ^ 2 = finiteExpVariance w x θ := by
    dsimp [finiteExpVariance, finiteExpMean]
    field_simp [hZ]
  rw [heq] at h
  exact h

theorem integral_pow_finiteExponentialLaw {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) (k : ℕ) :
    (∫ i, x i ^ k ∂(finiteExponentialLaw w hw x θ).toMeasure) =
      finiteExpMoment w x k θ / finiteExpPartition w x θ :=
  integral_finiteExponentialLaw w hw x θ (fun i => x i ^ k)

theorem integral_finiteExponentialLaw_eq_mean {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) :
    (∫ i, x i ∂(finiteExponentialLaw w hw x θ).toMeasure) = finiteExpMean w x θ := by
  simpa only [pow_one, finiteExpMean] using integral_pow_finiteExponentialLaw w hw x θ 1

theorem finiteExpVariance_eq_sum_centered_sq {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) :
    finiteExpVariance w x θ =
      (∑ i, (w i : ℝ) * Real.exp (θ * x i) * (x i - finiteExpMean w x θ) ^ 2) /
        finiteExpPartition w x θ := by
  symm
  have hsum : (∑ i, (w i : ℝ) * Real.exp (θ * x i) *
      (x i - finiteExpMean w x θ) ^ 2) =
      finiteExpMoment w x 2 θ - 2 * finiteExpMean w x θ * finiteExpMoment w x 1 θ +
        finiteExpMean w x θ ^ 2 * finiteExpPartition w x θ := by
    calc
      _ = ∑ i, ((w i : ℝ) * Real.exp (θ * x i) * x i ^ 2 -
          (2 * finiteExpMean w x θ) * ((w i : ℝ) * Real.exp (θ * x i) * x i ^ 1) +
          finiteExpMean w x θ ^ 2 * ((w i : ℝ) * Real.exp (θ * x i))) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
        rfl
  rw [hsum]
  have hZ := ne_of_gt (finiteExpPartition_pos w hw x θ)
  dsimp [finiteExpVariance, finiteExpMean]
  field_simp [hZ]; ring


theorem integral_centered_sq_finiteExponentialLaw {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) :
    (∫ i, (x i - finiteExpMean w x θ) ^ 2 ∂(finiteExponentialLaw w hw x θ).toMeasure) =
      finiteExpVariance w x θ := by
  rw [integral_finiteExponentialLaw, finiteExpVariance_eq_sum_centered_sq w hw x θ]

theorem finiteExpVariance_nonneg {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) :
    0 ≤ finiteExpVariance w x θ := by
  rw [← integral_centered_sq_finiteExponentialLaw w hw x θ]
  exact integral_nonneg fun _ => sq_nonneg _

/-- The derivative is the actual centered-square integral under the tilted law. -/
theorem hasDerivAt_finiteExpMean_actual_variance {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ) :
    HasDerivAt (finiteExpMean w x)
      (∫ i, (x i - (∫ j, x j ∂(finiteExponentialLaw w hw x θ).toMeasure)) ^ 2
        ∂(finiteExponentialLaw w hw x θ).toMeasure) θ := by
  rw [integral_finiteExponentialLaw_eq_mean, integral_centered_sq_finiteExponentialLaw]
  exact hasDerivAt_finiteExpMean w hw x θ

/-- Two positive weights at distinct values force a genuinely positive variance. -/
theorem finiteExpVariance_pos_of_two_weights {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (i j : α) (hi : 0 < w i) (hj : 0 < w j) (hij : x i ≠ x j) (θ : ℝ) :
    0 < finiteExpVariance w x θ := by
  classical
  have hwpos {k : α} (hk : 0 < w k) (hx : x k ≠ finiteExpMean w x θ) :
      0 < (w k : ℝ) * Real.exp (θ * x k) * (x k - finiteExpMean w x θ) ^ 2 := by
    have hkR : (0 : ℝ) < w k := by exact_mod_cast hk
    exact mul_pos (mul_pos hkR (Real.exp_pos _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  rw [finiteExpVariance_eq_sum_centered_sq w hw x θ]
  apply div_pos ?_ (finiteExpPartition_pos w hw x θ)
  apply Finset.sum_pos' (fun k _ => mul_nonneg (mul_nonneg (w k).coe_nonneg
    (Real.exp_pos _).le) (sq_nonneg _))
  by_cases hx : x i = finiteExpMean w x θ
  · refine ⟨j, Finset.mem_univ _, hwpos hj ?_⟩
    intro hjx
    exact hij (hx.trans hjx.symm)
  · exact ⟨i, Finset.mem_univ _, hwpos hi hx⟩

theorem strictMono_finiteExpMean {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (i j : α) (hi : 0 < w i) (hj : 0 < w j) (hij : x i ≠ x j) :
    StrictMono (finiteExpMean w x) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_finiteExpMean w hw x)
    (finiteExpVariance_pos_of_two_weights w hw x i j hi hj hij)

end CriticalTrees.Probability
