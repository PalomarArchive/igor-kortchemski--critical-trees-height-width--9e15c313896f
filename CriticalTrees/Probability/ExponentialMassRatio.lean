module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exact scalar ratio after the same exponential change of measure -/

@[expose] public section

namespace CriticalTrees.Probability

theorem ratio_of_exponential_mass_identities {M θ k l P Q A B : ℝ} (n : ℕ)
    (hM : 0 < M) (hB : 0 < B)
    (hP : P = M ^ (n + 1) * Real.exp (-θ * k) * A)
    (hQ : Q = M ^ n * Real.exp (-θ * l) * B) :
    0 < Q ∧ P / Q = M * Real.exp (-θ * (k - l)) * (A / B) := by
  have hQpos : 0 < Q := by rw [hQ]; positivity
  refine ⟨hQpos, ?_⟩
  have he : Real.exp (-θ * (k - l)) = Real.exp (-θ * k) / Real.exp (-θ * l) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hP, hQ, pow_succ, he]
  field_simp

end CriticalTrees.Probability
