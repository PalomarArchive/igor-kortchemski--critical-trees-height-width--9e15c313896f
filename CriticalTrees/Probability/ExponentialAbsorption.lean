module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing a finite-union prefactor into exponential decay

The eventual estimates are ordinary real inequalities, independent of any
identification of random-walk events. They apply to the two-sided union over
all prefix times used in the universal bridge-maximum bound.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- The two-sided finite-time union prefactor is absorbed by halving a positive
exponential rate. -/
theorem eventually_two_mul_succ_exp_le_half {c : ℝ} (hc : 0 < c) :
    ∀ᶠ (n : ℕ) in atTop,
      2 * ((n : ℝ) + 1) * Real.exp (-c * (n : ℝ)) ≤
        Real.exp (-(c / 2) * (n : ℝ)) := by
  have hlinear : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-(c / 2) * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c / 2) (half_pos hc)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have harg : Tendsto (fun n : ℕ => -((c / 2) * (n : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (half_pos hc) (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hexp : Tendsto
      (fun n : ℕ => Real.exp (-(c / 2) * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
  have hsum : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-(c / 2) * (n : ℝ)) +
        Real.exp (-(c / 2) * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using hlinear.add hexp
  filter_upwards [hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn
  have hsmall : 2 * ((n : ℝ) + 1) * Real.exp (-(c / 2) * (n : ℝ)) ≤ 1 := by
    nlinarith
  have hexp_split : Real.exp (-c * (n : ℝ)) =
      Real.exp (-(c / 2) * (n : ℝ)) * Real.exp (-(c / 2) * (n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    2 * ((n : ℝ) + 1) * Real.exp (-c * (n : ℝ)) =
        (2 * ((n : ℝ) + 1) * Real.exp (-(c / 2) * (n : ℝ))) *
          Real.exp (-(c / 2) * (n : ℝ)) := by
      rw [hexp_split]
      ring
    _ ≤ 1 * Real.exp (-(c / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _ = Real.exp (-(c / 2) * (n : ℝ)) := one_mul _

/-- The same absorption is available on any admissible-size filter. -/
theorem eventually_two_mul_succ_exp_le_half_filter {l : Filter ℕ} (hl : l ≤ atTop)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ (n : ℕ) in l,
      2 * ((n : ℝ) + 1) * Real.exp (-c * (n : ℝ)) ≤
        Real.exp (-(c / 2) * (n : ℝ)) :=
  (eventually_two_mul_succ_exp_le_half hc).filter_mono hl

end CriticalTrees.Probability
