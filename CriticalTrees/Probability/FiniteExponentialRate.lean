module

public import CriticalTrees.Probability.FiniteExponentialCalculus

/-! # Variational bounds for actual finite exponential tilts -/

@[expose] public section

open scoped BigOperators NNReal

namespace CriticalTrees.Probability

noncomputable def finiteExpRate {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (θ a : ℝ) : ℝ :=
  finiteExpPartition w x θ * Real.exp (-θ * a)

/-- Exponential tilting at its actual mean minimizes the exponential cost. -/
theorem finiteExpPartition_minimizes_at_mean {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ η : ℝ) :
    finiteExpPartition w x θ * Real.exp (-θ * finiteExpMean w x θ) ≤
      finiteExpPartition w x η * Real.exp (-η * finiteExpMean w x θ) := by
  let m := finiteExpMean w x θ
  let Δ := η - θ
  have hZ := ne_of_gt (finiteExpPartition_pos w hw x θ)
  have hm : finiteExpMoment w x 1 θ = m * finiteExpPartition w x θ :=
    (div_eq_iff hZ).mp rfl
  have hcenter : (∑ i, (w i : ℝ) * Real.exp (θ * x i) * (x i - m)) = 0 := by
    calc
      _ = (∑ i, (w i : ℝ) * Real.exp (θ * x i) * x i) -
          (∑ i, (w i : ℝ) * Real.exp (θ * x i) * m) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ = finiteExpMoment w x 1 θ - finiteExpPartition w x θ * m := by
        simp only [finiteExpMoment, pow_one, finiteExpPartition, Finset.sum_mul]
      _ = 0 := by rw [hm]; ring
  have hlin : (∑ i, (w i : ℝ) * Real.exp (θ * x i) * (1 + Δ * (x i - m))) =
      finiteExpPartition w x θ := by
    calc
      _ = finiteExpPartition w x θ +
          Δ * (∑ i, (w i : ℝ) * Real.exp (θ * x i) * (x i - m)) := by
        rw [finiteExpPartition, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [hcenter]; ring
  have hexp : (∑ i, (w i : ℝ) * Real.exp (θ * x i) * Real.exp (Δ * (x i - m))) =
      finiteExpPartition w x η * Real.exp (-Δ * m) := by
    rw [finiteExpPartition, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have he : θ * x i + Δ * (x i - m) = η * x i + -Δ * m := by dsimp [Δ]; ring
    calc
      _ = (w i : ℝ) * Real.exp (θ * x i + Δ * (x i - m)) := by
        rw [Real.exp_add]
        ring
      _ = (w i : ℝ) * Real.exp (η * x i + -Δ * m) := by rw [he]
      _ = _ := by rw [Real.exp_add]; ring
  have hweighted : finiteExpPartition w x θ ≤
      finiteExpPartition w x η * Real.exp (-Δ * m) := by
    calc
      _ = ∑ i, (w i : ℝ) * Real.exp (θ * x i) * (1 + Δ * (x i - m)) := hlin.symm
      _ ≤ ∑ i, (w i : ℝ) * Real.exp (θ * x i) * Real.exp (Δ * (x i - m)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (Δ * (x i - m))])
        exact mul_nonneg (w i).coe_nonneg (Real.exp_pos _).le
      _ = _ := hexp
  calc
    _ ≤ (finiteExpPartition w x η * Real.exp (-Δ * m)) * Real.exp (-θ * m) :=
      mul_le_mul_of_nonneg_right hweighted (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      have he : -Δ * m + -θ * m = -η * m := by dsimp [Δ]; ring
      rw [he]

theorem finiteExpRate_minimizes {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (θ η a : ℝ) (ha : finiteExpMean w x θ = a) :
    finiteExpRate w x θ a ≤ finiteExpRate w x η a := by
  simpa only [finiteExpRate, ha] using finiteExpPartition_minimizes_at_mean w hw x θ η

theorem finiteExpPartition_le_at_zero_of_mean_nonpos {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hm : finiteExpMean w x θ ≤ 0) :
    finiteExpPartition w x θ ≤ finiteExpPartition w x 0 := by
  have hmin := finiteExpPartition_minimizes_at_mean w hw x θ 0
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hmin
  have he : 1 ≤ Real.exp (-θ * finiteExpMean w x θ) :=
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hθ) hm)
  calc
    _ = finiteExpPartition w x θ * 1 := by ring
    _ ≤ finiteExpPartition w x θ * Real.exp (-θ * finiteExpMean w x θ) :=
      mul_le_mul_of_nonneg_left he (finiteExpPartition_pos w hw x θ).le
    _ ≤ _ := hmin

theorem finiteExpRate_change_target {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (x : α → ℝ) (θ a b : ℝ) :
    finiteExpRate w x θ b = finiteExpRate w x θ a * Real.exp (-θ * (b - a)) := by
  unfold finiteExpRate
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- An intermediate prescribed mean yields the rate drop, with no derivative
of the chosen tilting parameter. Only the lower comparison tilt must be nonnegative. -/
theorem finiteExpRate_three_targets_le {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (θs θu θr a_s a_u a_r : ℝ)
    (hu : finiteExpMean w x θu = a_u) (hr : finiteExpMean w x θr = a_r)
    (hθs : 0 ≤ θs) (hsu : a_s ≤ a_u) :
    finiteExpRate w x θr a_r ≤
      finiteExpRate w x θs a_s * Real.exp (-θu * (a_r - a_u)) := by
  have hmid : finiteExpRate w x θu a_u ≤ finiteExpRate w x θs a_s := by
    calc
      _ ≤ finiteExpRate w x θs a_u := finiteExpRate_minimizes w hw x θu θs a_u hu
      _ = finiteExpRate w x θs a_s * Real.exp (-θs * (a_u - a_s)) :=
        finiteExpRate_change_target w x θs a_s a_u
      _ ≤ finiteExpRate w x θs a_s * 1 := by
        apply mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθs)
            (sub_nonneg.mpr hsu)))
        exact mul_nonneg (finiteExpPartition_pos w hw x θs).le (Real.exp_pos _).le
      _ = _ := mul_one _
  calc
    _ ≤ finiteExpRate w x θu a_r := finiteExpRate_minimizes w hw x θr θu a_r hr
    _ = finiteExpRate w x θu a_u * Real.exp (-θu * (a_r - a_u)) :=
      finiteExpRate_change_target w x θu a_u a_r
    _ ≤ _ := mul_le_mul_of_nonneg_right hmid (Real.exp_pos _).le

end CriticalTrees.Probability
