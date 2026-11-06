module

public import CriticalTrees.Cauchy.TailKernelLimit
public import CriticalTrees.Cauchy.TailKernelBound
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dominated convergence of the actual normalized offspring-tail kernels -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem tail_kernel_integral_tendsto_one (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ)^2) :
    Tendsto (fun n : ℕ => ∫ t in Set.Ioi (1 : ℝ),
      (n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n) atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := exists_tail_kernel_bound μ L hmeas hpos hL hmass
  have hmeasF (n : ℕ) : Measurable (fun t : ℝ =>
      (n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n) :=
    ((((measurable_of_countable (fun k : ℕ => (μ k).toReal)).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const (n : ℝ)))).const_mul ((n : ℝ)^2)).div_const (L n))
  have hIb : Integrable (fun t : ℝ => C * t ^ (-3 / 2 : ℝ)) (volume.restrict (Set.Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul C
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)),
      ‖(n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n‖ ≤ C * t ^ (-3 / 2 : ℝ) := by
    filter_upwards [hC] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hn t ht.le
  have hlim : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)),
      Tendsto (fun n : ℕ => (n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n)
        atTop (𝓝 ((t⁻¹)^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tail_kernel_tendsto μ L hmeas hpos hL hmass ht.le
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => C * t ^ (-3 / 2 : ℝ))
    (Eventually.of_forall fun n => (hmeasF n).aestronglyMeasurable) hbound hIb hlim
  have hint : (∫ t in Set.Ioi (1 : ℝ), (t⁻¹)^2) = 1 := by
    have hid : (fun t : ℝ => (t⁻¹)^2) = (fun t : ℝ => t ^ (-2 : ℝ)) := by
      funext t
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
    rw [hid, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    norm_num
  simpa only [hint] using hconv

end CriticalTrees.Cauchy
