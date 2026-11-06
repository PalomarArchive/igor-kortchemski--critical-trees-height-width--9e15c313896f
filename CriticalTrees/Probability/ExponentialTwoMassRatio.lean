module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exact ratio under two exponential tilts at prescribed means -/

@[expose] public section

namespace CriticalTrees.Probability

theorem ratio_of_two_exponential_mass_identities {Mr Ms θr θs xr xs P Q A B : ℝ}
    (m : ℕ) (hm : 1 ≤ m) (hMs : 0 < Ms) (hB : 0 < B)
    (hP : P = Mr ^ m * Real.exp (-θr * ((m : ℝ) * xr)) * A)
    (hQ : Q = Ms ^ (m - 1) * Real.exp (-θs * ((m : ℝ) * xs)) * B) :
    0 < Q ∧ P / Q = Ms *
      ((Mr * Real.exp (-θr * xr)) / (Ms * Real.exp (-θs * xs))) ^ m * (A / B) := by
  have hQpos : 0 < Q := by rw [hQ]; positivity
  refine ⟨hQpos, ?_⟩
  have hexp (θ x : ℝ) : Real.exp (-θ * ((m : ℝ) * x)) = Real.exp (-θ * x) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hPpow : P = (Mr * Real.exp (-θr * xr)) ^ m * A := by
    rw [hP, hexp, mul_pow]
  have hQmul : Ms * Q = (Ms * Real.exp (-θs * xs)) ^ m * B := by
    rw [hQ, hexp, mul_pow]
    have hpow : Ms * Ms ^ (m - 1) = Ms ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc
      _ = (Ms * Ms ^ (m - 1)) * Real.exp (-θs * xs) ^ m * B := by ring
      _ = _ := by rw [hpow]
  have hrs : Ms * Real.exp (-θs * xs) ≠ 0 := ne_of_gt (mul_pos hMs (Real.exp_pos _))
  rw [div_pow]
  apply (div_eq_iff hQpos.ne').mpr
  rw [hPpow]
  calc
    _ = ((Mr * Real.exp (-θr * xr)) ^ m / (Ms * Real.exp (-θs * xs)) ^ m) *
        (Ms * Q) * (A / B) := by
      rw [hQmul]
      field_simp
    _ = _ := by ring

end CriticalTrees.Probability
