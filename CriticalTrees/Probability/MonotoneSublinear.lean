module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Extending sublinear growth from integer samples to the positive half-line -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- A nonnegative increasing function that is sublinear at integer arguments is
sublinear along all real arguments tending to infinity. -/
theorem tendsto_div_self_zero_of_monotone_nat {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hseq : Tendsto (fun n : ℕ => f (n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => f x / x) atTop (𝓝 0) := by
  have hceil := hseq.comp (tendsto_nat_ceil_atTop (α := ℝ))
  have hratio : Tendsto (fun x : ℝ => (Nat.ceil x : ℝ) / x) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop
  have hupper : Tendsto
      (fun x : ℝ => (f (Nat.ceil x : ℝ) / (Nat.ceil x : ℝ)) * ((Nat.ceil x : ℝ) / x))
      atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using hceil.mul hratio
  apply squeeze_zero' _ _ hupper
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact div_nonneg (hnonneg x hx) hx
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hceilpos : 0 < (Nat.ceil x : ℝ) := hxpos.trans_le (Nat.le_ceil x)
    calc
      f x / x ≤ f (Nat.ceil x : ℝ) / x :=
        div_le_div_of_nonneg_right
          (hf hxpos.le (Nat.cast_nonneg _) (Nat.le_ceil x)) hxpos.le
      _ = (f (Nat.ceil x : ℝ) / (Nat.ceil x : ℝ)) * ((Nat.ceil x : ℝ) / x) :=
        (div_mul_div_cancel₀ hceilpos.ne').symm

end CriticalTrees.Probability
