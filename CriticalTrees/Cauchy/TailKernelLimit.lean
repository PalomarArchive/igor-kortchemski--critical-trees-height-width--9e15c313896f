module

public import CriticalTrees.Probability.SlowVariationMovingRatio
public import CriticalTrees.StableTrees.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Pointwise limit of the actual local-mass tail kernel

This is the pointwise component of the tail-integral argument. Domination and
the tail Karamata theorem remain separate obligations.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The normalized actual atom at `floor(t*n)` tends to the reciprocal-square
kernel. Criticality is unnecessary for this pointwise assertion. -/
theorem tail_kernel_tendsto (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ)^2)
    {t : ℝ} (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n)
      atTop (𝓝 ((t⁻¹)^2)) := by
  let k : ℕ → ℕ := fun n => Nat.floor (t * (n : ℝ))
  let r : ℕ → ℝ := fun n => (k n : ℝ) / (n : ℝ)
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hr : Tendsto r atTop (𝓝 t) := by
    simpa only [r, k, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop htpos.le).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmove := Probability.slowlyVarying_ratio_of_tendsto_factor hmeas hpos hL
    (x := fun n : ℕ => (n : ℝ)) (r := r)
    tendsto_natCast_atTop_atTop hr htpos
  have hmove_eq : (fun n : ℕ => L (r n * (n : ℝ)) / L n) =ᶠ[atTop]
      (fun n : ℕ => L (k n : ℝ) / L n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
    have hcancel : r n * (n : ℝ) = (k n : ℝ) := by
      exact div_mul_cancel₀ _ hnpos.ne'
    rw [hcancel]
  have hLratio := Filter.Tendsto.congr' hmove_eq hmove
  have hkernel : Tendsto (fun n : ℕ => (L (k n : ℝ) / L n) * ((r n)⁻¹)^2)
      atTop (𝓝 ((t⁻¹)^2)) := by
    simpa only [one_mul] using hLratio.mul ((hr.inv₀ htpos.ne').pow 2)
  have heq : (fun n : ℕ => (L (k n : ℝ) / L n) * ((r n)⁻¹)^2) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ)^2 * (μ (k n)).toReal / L n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmul : (n : ℝ) ≤ t * (n : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)
    have hk : 1 ≤ k n := (Nat.one_le_floor_iff _).mpr (hnR.trans hmul)
    rw [hmass (k n) hk]
    dsimp only [r]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  exact Filter.Tendsto.congr' heq hkernel

end CriticalTrees.Cauchy
