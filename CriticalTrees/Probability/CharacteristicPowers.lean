module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-! # Elementary quantitative estimates for powers and the Gaussian factor -/

@[expose] public section

namespace CriticalTrees.Probability

theorem norm_pow_succ_sub_pow_succ_le (z w : ℂ) {q : ℝ} (hq : 0 ≤ q)
    (hz : ‖z‖ ≤ q) (hw : ‖w‖ ≤ q) (n : ℕ) :
    ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ (n + 1 : ℝ) * q ^ n * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : z ^ (n + 1 + 1) - w ^ (n + 1 + 1) =
        z * (z ^ (n + 1) - w ^ (n + 1)) + (z - w) * w ^ (n + 1) := by
      ring
    rw [hid]
    calc
      _ ≤ ‖z * (z ^ (n + 1) - w ^ (n + 1))‖ + ‖(z - w) * w ^ (n + 1)‖ :=
        norm_add_le _ _
      _ = ‖z‖ * ‖z ^ (n + 1) - w ^ (n + 1)‖ + ‖z - w‖ * ‖w‖ ^ (n + 1) := by
        rw [norm_mul, norm_mul, norm_pow]
      _ ≤ q * ((n + 1 : ℝ) * q ^ n * ‖z - w‖) + ‖z - w‖ * q ^ (n + 1) := by
        gcongr
      _ = _ := by push_cast; rw [pow_succ]; ring

/-- A global bound on the nonpositive real axis, requiring no restriction
that the argument be small. -/
theorem abs_exp_neg_sub_linear_le_sq {v : ℝ} (hv : 0 ≤ v) :
    |Real.exp (-v) - (1 - v)| ≤ v ^ 2 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Real.exp (-x) - 1 + x)
    (f' := fun x => 1 - Real.exp (-x))
    (C := v) (s := Set.Icc 0 v) (x := 0) (y := v)
    (fun x _ => by
      have hd := (((hasDerivAt_id x).neg.exp).sub_const 1).add (hasDerivAt_id x)
      exact (hd.congr_deriv (by simp; ring)).hasDerivWithinAt)
    (fun x hx => by
      have hxexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hlin := Real.add_one_le_exp (-x)
      linarith [hx.2])
    (convex_Icc 0 v) ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg hv, sub_eq_add_neg, pow_two, add_assoc, add_comm, add_left_comm] using h

end CriticalTrees.Probability
