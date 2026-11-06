module

public import CriticalTrees.Probability.SlowVariationReciprocal
import Mathlib.Tactic

/-! # Integrable domination near a zero dilation for positive antitone slow variation

The reciprocal Potter bound controls dilation factors above the eventual
threshold. Antitonicity and one fixed positive value control the remaining
small factors. This is a bound to use in an Abelian integral theorem.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

theorem exists_antitone_slowlyVarying_small_factor_bound {f : ℝ → ℝ}
    (hf : Antitone f) (hpos : ∀ x : ℝ, 0 < f x) (hL : StableTrees.SlowlyVarying f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ x : ℝ, B ≤ x → ∀ t : ℝ, 0 < t → t ≤ 1 →
      f (t * x) / f x ≤ K * t ^ (-ε) := by
  obtain ⟨C, B, hC, hB, hbound⟩ := exists_slowlyVarying_potter_reverse
    hf.measurable (Eventually.of_forall hpos) hL hε
  let A : ℝ := f 0 / f B
  let K : ℝ := C * max 1 A
  have hA : 0 < A := div_pos (hpos 0) (hpos B)
  have hK : 0 < K := mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hCK : C ≤ K := by
    dsimp [K]
    exact le_mul_of_one_le_right hC.le (le_max_left _ _)
  have hACK : A * C ≤ K := by
    dsimp [K]
    rw [mul_comm A C]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le
  refine ⟨K, B, hK, hB, ?_⟩
  intro x hx t ht ht1
  have hxpos : 0 < x := hB.trans_le hx
  have htx : 0 < t * x := mul_pos ht hxpos
  have htxle : t * x ≤ x := mul_le_of_le_one_left hxpos.le ht1
  have hinvpow : (t⁻¹) ^ ε = t ^ (-ε) := (Real.rpow_neg_eq_inv_rpow t ε).symm
  have hpow : 0 ≤ t ^ (-ε) := Real.rpow_nonneg ht.le _
  by_cases hBt : B ≤ t * x
  · have hfrac : x / (t * x) = t⁻¹ := by field_simp
    calc
      f (t * x) / f x ≤ C * (x / (t * x)) ^ ε := hbound (t * x) x hBt htxle
      _ = C * t ^ (-ε) := by rw [hfrac, hinvpow]
      _ ≤ K * t ^ (-ε) := mul_le_mul_of_nonneg_right hCK hpow
  · have htxB : t * x ≤ B := (le_of_not_ge hBt)
    have hratio : x / B ≤ t⁻¹ := by
      apply (div_le_iff₀ hB).mpr
      apply (le_inv_mul_iff₀ ht).mpr
      simpa only [mul_comm] using htxB
    have hpower : (x / B) ^ ε ≤ t ^ (-ε) := by
      rw [← hinvpow]
      exact Real.rpow_le_rpow (div_nonneg hxpos.le hB.le) hratio hε.le
    have hbase : f B / f x ≤ C * (x / B) ^ ε := hbound B x le_rfl hx
    calc
      f (t * x) / f x ≤ f 0 / f x :=
        div_le_div_of_nonneg_right (hf htx.le) (hpos x).le
      _ = A * (f B / f x) := by
        dsimp [A]
        rw [div_mul_div_cancel₀ (hpos B).ne']
      _ ≤ A * (C * (x / B) ^ ε) := mul_le_mul_of_nonneg_left hbase hA.le
      _ ≤ A * (C * t ^ (-ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower hC.le) hA.le
      _ = (A * C) * t ^ (-ε) := by ring
      _ ≤ K * t ^ (-ε) := mul_le_mul_of_nonneg_right hACK hpow

end CriticalTrees.Probability
