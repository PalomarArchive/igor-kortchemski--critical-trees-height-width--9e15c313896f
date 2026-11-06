module

public import CriticalTrees.Cauchy.InverseBounds
public import CriticalTrees.Cauchy.InverseLogLimit

/-! # Survival generation time in the integral scale -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The proved inverse bounds and sublinear logarithm identify the integral
scale of the actual survival probability, without a slow-variation premise. -/
theorem survivalScale_survival_div_tendsto_one (μ : PMF ℕ)
    (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (fun n : ℕ => survivalScale μ (survival μ n) / (n : ℝ))
      atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := inverse_survival_bounds μ hm hne
  have hu : Tendsto (fun n : ℕ =>
      1 - C * (Real.log (inverseSurvivalScale μ n) / (n : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((inverse_log_div_tendsto_zero μ hm hne).const_mul C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (le_div_iff₀ hp).mpr (by simpa using (hC n hn).1.le)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    calc
      _ ≤ ((n : ℝ) - C * Real.log (inverseSurvivalScale μ n)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (hC n hn).2.le hp.le
      _ = _ := by rw [sub_div, div_self hp.ne', mul_div_assoc]

end CriticalTrees.Cauchy
