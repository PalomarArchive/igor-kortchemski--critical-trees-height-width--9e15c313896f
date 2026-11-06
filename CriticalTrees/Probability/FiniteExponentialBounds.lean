module

public import CriticalTrees.Probability.FiniteExponentialCalculus

/-! # Bounded-support estimates for finite exponential tilts -/

@[expose] public section

open scoped BigOperators NNReal

namespace CriticalTrees.Probability

theorem finiteExpSecondMoment_le_sq {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (H : ℝ) (hx : ∀ i, |x i| ≤ H) (θ : ℝ) :
    finiteExpMoment w x 2 θ / finiteExpPartition w x θ ≤ H ^ 2 := by
  apply (div_le_iff₀ (finiteExpPartition_pos w hw x θ)).2
  calc
    _ ≤ ∑ i, (w i : ℝ) * Real.exp (θ * x i) * H ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (hx i)).1 (abs_le.mp (hx i)).2)
        (mul_nonneg (w i).coe_nonneg (Real.exp_pos _).le)
    _ = H ^ 2 * finiteExpPartition w x θ := by
      rw [← Finset.sum_mul]
      unfold finiteExpPartition
      ring

theorem finiteExpVariance_le_sq {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (H : ℝ) (hx : ∀ i, |x i| ≤ H) (θ : ℝ) :
    finiteExpVariance w x θ ≤ H ^ 2 := by
  have hsecond := finiteExpSecondMoment_le_sq w hw x H hx θ
  dsimp [finiteExpVariance]
  linarith [sq_nonneg (finiteExpMean w x θ)]

theorem finiteExpMean_sub_le_sq_mul_sub {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (H : ℝ) (hx : ∀ i, |x i| ≤ H) (θ₀ θ₁ : ℝ) (hθ : θ₀ ≤ θ₁) :
    finiteExpMean w x θ₁ - finiteExpMean w x θ₀ ≤ H ^ 2 * (θ₁ - θ₀) := by
  apply image_sub_le_mul_sub_of_deriv_le
    (fun θ => (hasDerivAt_finiteExpMean w hw x θ).differentiableAt) ?_ hθ
  intro θ
  rw [(hasDerivAt_finiteExpMean w hw x θ).deriv]
  exact finiteExpVariance_le_sq w hw x H hx θ

/-- A positive target shift requires a uniformly positive tilting parameter. -/
theorem finiteExp_target_gap_le_sq_mul {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (H : ℝ) (hx : ∀ i, |x i| ≤ H) (θ a s : ℝ)
    (hθ : 0 ≤ θ) (hzero : finiteExpMean w x 0 ≤ a - s)
    (hmean : finiteExpMean w x θ = a) :
    s ≤ H ^ 2 * θ := by
  have h := finiteExpMean_sub_le_sq_mul_sub w hw x H hx 0 θ hθ
  rw [hmean, sub_zero] at h
  linarith

theorem finiteExp_tilt_ge_gap_div_sq {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (H : ℝ) (hH : 0 < H) (hx : ∀ i, |x i| ≤ H) (θ a s : ℝ)
    (hθ : 0 ≤ θ) (hzero : finiteExpMean w x 0 ≤ a - s)
    (hmean : finiteExpMean w x θ = a) :
    s / H ^ 2 ≤ θ := by
  apply (div_le_iff₀ (pow_pos hH 2)).2
  simpa only [mul_comm] using finiteExp_target_gap_le_sq_mul w hw x H hx θ a s hθ hzero hmean

theorem finiteExpPartition_le_sum_mul_exp {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (H L θ : ℝ)
    (hH : 0 ≤ H) (hx : ∀ i, |x i| ≤ H) (hθ : 0 ≤ θ) (hθL : θ ≤ L) :
    finiteExpPartition w x θ ≤ (∑ i, (w i : ℝ)) * Real.exp (H * L) := by
  calc
    _ ≤ ∑ i, (w i : ℝ) * Real.exp (H * L) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (w i).coe_nonneg
      calc
        θ * x i ≤ θ * H := mul_le_mul_of_nonneg_left (abs_le.mp (hx i)).2 hθ
        _ ≤ L * H := mul_le_mul_of_nonneg_right hθL hH
        _ = H * L := mul_comm _ _
    _ = _ := by rw [Finset.sum_mul]

end CriticalTrees.Probability
