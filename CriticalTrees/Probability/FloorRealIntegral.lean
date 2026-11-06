module

public import CriticalTrees.Probability.FloorIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Real integrals of finite-valued nonnegative floor steps

The identity includes the standard totalization at infinite total mass.
Applications claiming finite expectations must separately prove finiteness.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace CriticalTrees.Probability

theorem integral_nat_floor_toReal_tail (f : ℕ → ℝ≥0∞) (hf : ∀ k, f k ≠ ∞) (n : ℕ) :
    (∫ x in Set.Ici (n : ℝ), (f (Nat.floor x)).toReal ∂volume) =
      (∑' k : ℕ, if n ≤ k then f k else 0).toReal := by
  have hm : Measurable (fun x : ℝ => (f (Nat.floor x)).toReal) :=
    (measurable_of_countable (fun k => (f k).toReal)).comp Nat.measurable_floor
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hm.aestronglyMeasurable]
  congr 1
  calc
    _ = ∫⁻ x in Set.Ici (n : ℝ), f (Nat.floor x) ∂volume :=
      lintegral_congr (fun x => ENNReal.ofReal_toReal (hf _))
    _ = _ := lintegral_nat_floor_tail f n

end CriticalTrees.Probability
