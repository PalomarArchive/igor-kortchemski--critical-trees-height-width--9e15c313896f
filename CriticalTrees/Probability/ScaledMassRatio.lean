module

public import Mathlib.Analysis.Real.Sqrt

/-! # Ratios of two masses with a common local-limit scaling -/

@[expose] public section

namespace CriticalTrees.Probability

theorem mass_ratio_le_of_scaled_errors {P Q σ t u g e η : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ) (hu : 0 < u) (hut : u ≤ t)
    (hη : 0 ≤ η) (heg : e < g) (hsmall : 2 * e ≤ η * (g - e))
    (hPe : |σ * t * P - g| ≤ e) (hQe : |σ * u * Q - g| ≤ e) :
    0 < Q ∧ P / Q ≤ 1 + η := by
  have hscale : 0 < σ * u := mul_pos hσ hu
  have hQlower : g - e ≤ σ * u * Q := by linarith [(abs_le.mp hQe).1]
  have hQ : 0 < Q := pos_of_mul_pos_right ((sub_pos.mpr heg).trans_le hQlower) hscale.le
  have hPupper : σ * u * P ≤ g + e := by
    calc
      _ ≤ σ * t * P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hut hσ.le) hP
      _ ≤ _ := by linarith [(abs_le.mp hPe).2]
  have hupper : σ * u * P ≤ (1 + η) * (σ * u * Q) := by
    calc
      _ ≤ g + e := hPupper
      _ ≤ (1 + η) * (g - e) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hQlower (by linarith)
  have hcancel : P ≤ (1 + η) * Q := by
    apply le_of_mul_le_mul_left (a := σ * u) ?_ hscale
    nlinarith only [hupper]
  exact ⟨hQ, (div_le_iff₀ hQ).2 hcancel⟩

end CriticalTrees.Probability
