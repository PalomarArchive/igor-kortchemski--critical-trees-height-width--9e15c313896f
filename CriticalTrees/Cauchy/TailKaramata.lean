module

public import CriticalTrees.Cauchy.TailKernelConvergence
public import CriticalTrees.Cauchy.TailKernelIntegral

/-! # The actual integer offspring-tail Karamata asymptotic

The discrete tail is identified with an integral of the actual floor-atom
kernel. Measurable uniform convergence and the proved Potter bound supply
pointwise convergence and integrable domination. No monotonicity is assumed.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem tail_probability_ratio_tendsto_one (μ : PMF ℕ) (L : ℝ → ℝ)
    (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ)^2) :
    Tendsto (fun n : ℕ => (n : ℝ) * (μ.toMeasure {k : ℕ | n ≤ k}).toReal / L n)
      atTop (𝓝 1) := by
  apply (tail_kernel_integral_tendsto_one μ L hmeas hpos hL hmass).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact integral_scaled_nat_floor_atom_tail μ n hn (L n)

/-- Source line 714: the inclusive tail is asymptotic to `L(n)/n`, with its
coefficient recovered canonically from the actual offspring mass. -/
theorem local_tail_karamata (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (μ.toMeasure {k : ℕ | n ≤ k}).toReal /
      localMassCoefficient μ n) atTop (𝓝 1) := by
  obtain ⟨_, L, hmeas, hpos, hL, hmass⟩ := hμ
  apply (tail_probability_ratio_tendsto_one μ L hmeas hpos hL hmass).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcoeff : localMassCoefficient μ n = L n := by
    rw [localMassCoefficient, hmass n hn]
    field_simp
  rw [hcoeff]

end CriticalTrees.Cauchy
