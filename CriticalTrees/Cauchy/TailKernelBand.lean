module

public import CriticalTrees.Cauchy.TailKernelConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The actual normalized first-moment kernel on a fixed finite band

This pointwise-and-dominated integral limit uses the actual PMF atoms, with no
criticality or monotonicity premise.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- On a fixed band `[1,c]`, the first-moment kernel integrates asymptotically
to `log c`, including the empty-band endpoint `c=1`. -/
theorem tail_kernel_band_tendsto_log (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ)^2)
    {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun n : ℕ => ∫ t in Set.Ioc (1 : ℝ) c,
      ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
        ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n))
      atTop (𝓝 (Real.log c)) := by
  obtain ⟨C, _, hC⟩ := exists_tail_kernel_bound μ L hmeas hpos hL hmass
  have hfloor (n : ℕ) : Measurable (fun t : ℝ => (Nat.floor (t * (n : ℝ)) : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const (n : ℝ)))
  have hatom (n : ℕ) : Measurable (fun t : ℝ => (μ (Nat.floor (t * (n : ℝ)))).toReal) :=
    (measurable_of_countable (fun k : ℕ => (μ k).toReal)).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const (n : ℝ)))
  have hmeasF (n : ℕ) : Measurable (fun t : ℝ =>
      ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
        ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n)) :=
    ((hfloor n).div_const (n : ℝ)).mul
      (((hatom n).const_mul ((n : ℝ)^2)).div_const (L n))
  have hIb : Integrable (fun t : ℝ => (c * C) * t ^ (-3 / 2 : ℝ))
      (volume.restrict (Set.Ioc 1 c)) :=
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul
      (c * C)).mono_measure (Measure.restrict_mono (fun _ ht => ht.1) le_rfl)
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume.restrict (Set.Ioc (1 : ℝ) c),
      ‖((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
        ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n)‖ ≤
          (c * C) * t ^ (-3 / 2 : ℝ) := by
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hfrac : (Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ) ≤ t := by
      apply (div_le_iff₀ hnpos).mpr
      exact Nat.floor_le (mul_nonneg (zero_lt_one.trans ht.1).le hnpos.le)
    have hnorm : ‖(Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)‖ ≤ c := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnpos.le)]
      exact hfrac.trans ht.2
    rw [norm_mul]
    calc
      _ ≤ c * (C * t ^ (-3 / 2 : ℝ)) :=
        mul_le_mul hnorm (hn t ht.1.le) (norm_nonneg _) (zero_le_one.trans hc)
      _ = (c * C) * t ^ (-3 / 2 : ℝ) := by ring
  have hlim : ∀ᵐ t ∂volume.restrict (Set.Ioc (1 : ℝ) c),
      Tendsto (fun n : ℕ => ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
        ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n))
        atTop (𝓝 (t⁻¹)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hratio : Tendsto (fun n : ℕ => (Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ))
        atTop (𝓝 t) := by
      simpa only [Function.comp_def] using
        (tendsto_nat_floor_mul_div_atTop (zero_lt_one.trans ht.1).le).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    have hvalue : t * (t⁻¹)^2 = t⁻¹ := by
      field_simp [(zero_lt_one.trans ht.1).ne']
    simpa only [hvalue] using hratio.mul (tail_kernel_tendsto μ L hmeas hpos hL hmass ht.1.le)
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => (c * C) * t ^ (-3 / 2 : ℝ))
    (Eventually.of_forall fun n => (hmeasF n).aestronglyMeasurable) hbound hIb hlim
  have hint : (∫ t in Set.Ioc (1 : ℝ) c, t⁻¹) = Real.log c := by
    rw [← intervalIntegral.integral_of_le hc,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hc), div_one]
  simpa only [hint] using hconv

end CriticalTrees.Cauchy
