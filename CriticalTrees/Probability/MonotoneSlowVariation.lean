module

public import CriticalTrees.StableTrees.Defs
public import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Tactic

/-! # Slow variation of an antitone positive function from integer samples

This applies monotonicity to the actual tail expectation, not to the arbitrary
slowly varying local mass coefficient.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- Integer dilation limits control every fixed real dilation at least one. -/
theorem antitone_ratio_tendsto_one_of_nat_dilations {f : ℝ → ℝ}
    (hf : Antitone f) (hpos : ∀ x : ℝ, 0 < f x)
    (hlim : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun n : ℕ => f ((m : ℝ) * n) / f n) atTop (𝓝 1))
    {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun x : ℝ => f (c * x) / f x) atTop (𝓝 1) := by
  let m : ℕ := Nat.ceil (2 * c)
  have hm : 1 ≤ m := by
    have hceil := Nat.le_ceil (2 * c)
    have hmR : (1 : ℝ) ≤ m := by dsimp [m]; linarith
    exact_mod_cast hmR
  have hlow := (hlim m hm).comp (tendsto_nat_floor_atTop (α := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hn1 : 1 ≤ Nat.floor x := (Nat.le_floor_iff hx0).mpr (by simpa using (show (1 : ℝ) ≤ x by linarith))
    have hn1R : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hn1
    have hx2 : x ≤ 2 * (Nat.floor x : ℝ) := by
      have h := Nat.lt_floor_add_one x
      linarith
    have hcn : c * x ≤ (m : ℝ) * (Nat.floor x : ℝ) :=
      (mul_le_mul_of_nonneg_left hx2 (by linarith)).trans (by
        calc
          c * (2 * (Nat.floor x : ℝ)) = (2 * c) * (Nat.floor x : ℝ) := by ring
          _ ≤ (m : ℝ) * (Nat.floor x : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * c)) (Nat.cast_nonneg _))
    exact (div_le_div_of_nonneg_right (hf hcn) (hpos _).le).trans
      (div_le_div_of_nonneg_left (hpos _).le (hpos x) (hf (Nat.floor_le hx0)))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (div_le_one (hpos x)).mpr (hf (by nlinarith))

/-- A positive antitone function with all integer dilation ratios tending to
one is slowly varying on the full real half-line. -/
theorem slowlyVarying_of_antitone_nat_dilations {f : ℝ → ℝ}
    (hf : Antitone f) (hpos : ∀ x : ℝ, 0 < f x)
    (hlim : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun n : ℕ => f ((m : ℝ) * n) / f n) atTop (𝓝 1)) :
    StableTrees.SlowlyVarying f := by
  intro c hc
  by_cases hc1 : 1 ≤ c
  · exact antitone_ratio_tendsto_one_of_nat_dilations hf hpos hlim hc1
  · have hi1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr (le_of_not_ge hc1)
    have hi := antitone_ratio_tendsto_one_of_nat_dilations hf hpos hlim hi1
    have hbase : Tendsto (fun x : ℝ => c * x) atTop atTop :=
      tendsto_id.const_mul_atTop hc
    have h := (hi.comp hbase).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [Function.comp_def, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
      inv_div, inv_one] using h

end CriticalTrees.Probability
