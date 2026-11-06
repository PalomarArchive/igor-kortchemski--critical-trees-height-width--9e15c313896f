module

public import Mathlib.Analysis.Real.Sqrt

/-! # A coarse ratio bound with two local-limit scales -/

@[expose] public section

namespace CriticalTrees.Probability

theorem mass_ratio_le_of_two_scaled_half_errors {P Q σp σq t u g : ℝ}
    (hP : 0 ≤ P) (hσp : 0 < σp) (hσq : 0 < σq)
    (hu : 0 < u) (hut : u ≤ t) (hg : 0 < g)
    (hPe : |σp * t * P - g| ≤ g / 2) (hQe : |σq * u * Q - g| ≤ g / 2) :
    0 < Q ∧ P / Q ≤ 3 * σq / σp := by
  have hQlower : g / 2 ≤ σq * u * Q := by linarith [(abs_le.mp hQe).1]
  have hQ : 0 < Q :=
    pos_of_mul_pos_right ((half_pos hg).trans_le hQlower) (mul_pos hσq hu).le
  have hPupper : σp * u * P ≤ 3 * g / 2 := by
    calc
      _ ≤ σp * t * P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hut hσp.le) hP
      _ ≤ _ := by linarith [(abs_le.mp hPe).2]
  have hscaled : σp * u * P ≤ 3 * (σq * u * Q) := by linarith
  have hcancel : σp * P ≤ 3 * σq * Q := by
    apply le_of_mul_le_mul_left (a := u) ?_ hu
    nlinarith only [hscaled]
  refine ⟨hQ, (div_le_div_iff₀ hQ hσp).2 ?_⟩
  nlinarith only [hcancel]

end CriticalTrees.Probability
