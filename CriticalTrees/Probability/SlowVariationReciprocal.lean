module

public import CriticalTrees.Probability.SlowVariationPotter
public import CriticalTrees.StableTrees.Defs

/-! # Reciprocal slow variation and reverse-ratio Potter bounds -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Probability

/-- Ratio slow variation is preserved by reciprocals. Totalized inversion
causes no problem because the limiting ratio is the nonzero number one. -/
theorem slowlyVarying_inv {L : ℝ → ℝ} (hL : StableTrees.SlowlyVarying L) :
    StableTrees.SlowlyVarying (fun x => (L x)⁻¹) := by
  intro a ha
  simpa only [inv_div, inv_div_inv, inv_one] using (hL a ha).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)

/-- Applying the proved upper Potter bound to the reciprocal controls the
opposite ratio, still without monotonicity of the slowly varying function. -/
theorem exists_slowlyVarying_potter_reverse {L : ℝ → ℝ} (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ x y : ℝ, B ≤ x → x ≤ y →
      L x / L y ≤ C * (y / x) ^ ε := by
  have hipos : ∀ᶠ x : ℝ in atTop, 0 < (L x)⁻¹ := hpos.mono fun _ hx => inv_pos.mpr hx
  obtain ⟨C, B, hC, hB, h⟩ := exists_slowlyVarying_potter_upper
    hmeas.inv hipos (slowlyVarying_inv hL) hε
  refine ⟨C, B, hC, hB, ?_⟩
  intro x y hx hxy
  simpa only [Pi.inv_apply, inv_div_inv] using h x y hx hxy

end CriticalTrees.Probability
