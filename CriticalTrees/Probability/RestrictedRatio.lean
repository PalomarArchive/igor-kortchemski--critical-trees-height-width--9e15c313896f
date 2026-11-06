module

public import Mathlib.Basic.ENNReal.Inv

/-! # Cancelling the retained mass in a restricted probability ratio -/

@[expose] public section

open scoped ENNReal

namespace CriticalTrees.Probability

/-- The exact retained-mass identity and a disjoint-event lower bound imply
the division-free ratio estimate; no positive exceptional probability is needed. -/
theorem restricted_ratio_bound {A a z p c : ℝ≥0∞} (m : ℕ)
    (ha0 : a ≠ 0) (hatop : a ≠ ⊤) (ha1 : a ≤ 1)
    (hmass : A*z = a^(m+1)*p) (hdom : a^m*c ≤ z) : A*c ≤ p := by
  apply (ENNReal.mul_le_mul_iff_left (pow_ne_zero _ ha0) (ENNReal.pow_ne_top hatop)).mp
  calc
    (A*c)*a^m = A*(a^m*c) := by ac_rfl
    _ ≤ A*z := mul_le_mul_right hdom A
    _ = a^(m+1)*p := hmass
    _ ≤ a^m*p := by
      rw [pow_succ]
      calc
        a^m*a*p ≤ a^m*1*p := mul_le_mul_left (mul_le_mul_right ha1 (a^m)) p
        _ = a^m*p := by rw [mul_one]
    _ = p*a^m := mul_comm _ _

end CriticalTrees.Probability
