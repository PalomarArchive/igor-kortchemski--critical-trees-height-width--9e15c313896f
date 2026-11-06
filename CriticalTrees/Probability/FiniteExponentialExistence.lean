module

public import CriticalTrees.Probability.FiniteExponentialBounds
public import Mathlib.Topology.Order.IntermediateValue

/-! # Uniform upper parameters and existence of finite exponential tilts -/

@[expose] public section

open scoped BigOperators NNReal

namespace CriticalTrees.Probability

/-- A positive atom at a value at least one supplies a common finite upper
parameter, using only a lower bound on that atom and total mass at most one. -/
theorem finiteExpMean_pos_at_uniform_upper {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (hx : ∀ i, -1 ≤ x i) (hmass : (∑ i, (w i : ℝ)) ≤ 1)
    (j : α) (hj : 1 ≤ x j) (a : ℝ) (ha : 0 < a) (haw : a ≤ (w j : ℝ)) :
    0 < 1 / a + 1 ∧ 0 < finiteExpMean w x (1 / a + 1) := by
  classical
  let L : ℝ := 1 / a + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let t : α → ℝ := fun i => (w i : ℝ) * Real.exp (L * x i) * x i
  have hnonneg : ∀ i, 0 ≤ t i + (w i : ℝ) := by
    intro i
    by_cases hi : 0 ≤ x i
    · exact add_nonneg (mul_nonneg (mul_nonneg (w i).coe_nonneg (Real.exp_pos _).le) hi)
        (w i).coe_nonneg
    · have hxi : x i ≤ 0 := (lt_of_not_ge hi).le
      have he : Real.exp (L * x i) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hL.le hxi)
      have hxprod : x i ≤ Real.exp (L * x i) * x i := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right he hxi
      have hbase : 0 ≤ 1 + Real.exp (L * x i) * x i := by linarith [hx i]
      have h := mul_nonneg (w i).coe_nonneg hbase
      dsimp [t]
      nlinarith
  have hjterm : a * Real.exp L ≤ t j + (w j : ℝ) := by
    calc
      _ ≤ (w j : ℝ) * Real.exp L := mul_le_mul_of_nonneg_right haw (Real.exp_pos _).le
      _ ≤ (w j : ℝ) * Real.exp (L * x j) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (w j).coe_nonneg
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hj hL.le
      _ ≤ (w j : ℝ) * Real.exp (L * x j) * x j := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hj (mul_nonneg (w j).coe_nonneg (Real.exp_pos _).le)
      _ ≤ _ := le_add_of_nonneg_right (w j).coe_nonneg
  have hsum : a * Real.exp L ≤ finiteExpMoment w x 1 L + ∑ i, (w i : ℝ) := by
    calc
      _ ≤ ∑ i, (t i + (w i : ℝ)) :=
        hjterm.trans (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j))
      _ = _ := by simp only [Finset.sum_add_distrib, finiteExpMoment, pow_one, t]
  have hlinear : 1 < a * (1 + L) := by
    have heq : a * (1 + L) = 1 + 2 * a := by
      dsimp [L]
      field_simp [ne_of_gt ha]; ring
    rw [heq]
    linarith
  have hexp : 1 < a * Real.exp L := hlinear.trans_le
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp L]) ha.le)
  have hmoment : 0 < finiteExpMoment w x 1 L := by linarith
  exact ⟨hL, div_pos hmoment (finiteExpPartition_pos w hw x L)⟩

theorem exists_finiteExpMean_eq {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (hw : ∑ i, w i ≠ 0) (x : α → ℝ)
    (L a : ℝ) (hL : 0 ≤ L) (hzero : finiteExpMean w x 0 ≤ a)
    (hupper : a ≤ finiteExpMean w x L) :
    ∃ θ ∈ Set.Icc 0 L, finiteExpMean w x θ = a := by
  have hc : Continuous (finiteExpMean w x) :=
    (show Differentiable ℝ (finiteExpMean w x) from
      fun θ => (hasDerivAt_finiteExpMean w hw x θ).differentiableAt).continuous
  exact intermediate_value_Icc hL hc.continuousOn ⟨hzero, hupper⟩

end CriticalTrees.Probability
