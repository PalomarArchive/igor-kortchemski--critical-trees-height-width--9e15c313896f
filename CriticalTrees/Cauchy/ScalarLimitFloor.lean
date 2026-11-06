module

public import CriticalTrees.Probability.FloorIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # Signed, summable floor-step integrals for the scalar residual -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Cauchy

private theorem floor_partition : Ici (0 : ℝ) = ⋃ k : ℕ, Ico (k : ℝ) ((k : ℝ) + 1) := by
  ext x
  constructor
  · intro hx
    exact mem_iUnion.mpr ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact (Nat.cast_nonneg k).trans hk.1

private theorem integral_floor_step (f : ℕ → ℝ) (k : ℕ) :
    (∫ x in Ico (k : ℝ) ((k : ℝ) + 1), f ⌊x⌋₊) = f k := by
  calc
    _ = ∫ _x in Ico (k : ℝ) ((k : ℝ) + 1), f k := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      dsimp only
      rw [Nat.floor_eq_on_Ico k x hx]
    _ = _ := by simp

theorem integrable_nat_floor_of_summable_norm (f : ℕ → ℝ)
    (hf : Summable (fun k => ‖f k‖)) :
    IntegrableOn (fun x : ℝ => f ⌊x⌋₊) (Ici 0) := by
  rw [floor_partition]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro k
    apply (integrableOn_const (C := f k) (s := Ico (k : ℝ) ((k : ℝ) + 1)) (by simp)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Nat.floor_eq_on_Ico k x hx]
  · exact hf.congr (fun k => (integral_floor_step (fun j => ‖f j‖) k).symm)

theorem integral_nat_floor_of_summable_norm (f : ℕ → ℝ)
    (hf : Summable (fun k => ‖f k‖)) :
    (∫ x in Ici (0 : ℝ), f ⌊x⌋₊) = ∑' k, f k := by
  have hi := integrable_nat_floor_of_summable_norm f hf
  rw [floor_partition] at hi ⊢
  have hd : Pairwise (fun i j : ℕ => Disjoint
      (Ico (i : ℝ) ((i : ℝ) + 1)) (Ico (j : ℝ) ((j : ℝ) + 1))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij ((Nat.floor_eq_on_Ico i x hxi).symm.trans (Nat.floor_eq_on_Ico j x hxj))
  rw [integral_iUnion (fun _ => measurableSet_Ico) hd hi]
  simp only [integral_floor_step]

theorem integral_scaled_nat_floor_of_summable_norm (f : ℕ → ℝ)
    (hf : Summable (fun k => ‖f k‖)) {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), a * f ⌊x * a⌋₊) = ∑' k, f k := by
  rw [integral_const_mul, integral_comp_mul_right_Ioi (fun x : ℝ => f ⌊x⌋₊) 0 ha,
    zero_mul, ← integral_Ici_eq_integral_Ioi, integral_nat_floor_of_summable_norm f hf]
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

end CriticalTrees.Cauchy
