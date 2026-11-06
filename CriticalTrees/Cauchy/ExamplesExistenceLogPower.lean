module

public import CriticalTrees.Cauchy.ExamplesExistence
public import CriticalTrees.Cauchy.ExamplesLogPower

/-! # Existence of critical laws for the first explicit example -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem measurable_real_rpow_const (p : ℝ) : Measurable (fun t : ℝ => t ^ p) := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
  intro x hx
  exact (Real.continuousAt_rpow_const x p (Or.inl (by simpa using hx))).continuousWithinAt

/-- Example 1 is nonvacuous for every positive exponent: there exists a
critical local-Cauchy law with the requested actual coefficient equivalent. -/
theorem example1_exists {β : ℝ} (hβ : 0 < β) :
    ∃ μ : PMF ℕ, IsLocalCauchy μ ∧
      Tendsto (fun n : ℕ => localMassCoefficient μ n /
        (β * (Real.log (n : ℝ)) ^ (-1 - β))) atTop (𝓝 1) := by
  let L : ℝ → ℝ := fun x => β * (Real.log x) ^ (-1 - β)
  have hmeas : Measurable L :=
    measurable_const.mul ((measurable_real_rpow_const (-1 - β)).comp Real.measurable_log)
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < L x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
    exact mul_pos hβ (Real.rpow_pos_of_pos hx _)
  have hslow : StableTrees.SlowlyVarying L := by
    intro c hc
    apply (log_rpow_slowlyVarying (-1 - β) c hc).congr'
    filter_upwards [] with x
    dsimp only [L]
    rw [mul_div_mul_left _ _ hβ.ne']
  obtain ⟨μ, hμ, heq⟩ := exists_isLocalCauchy_of_summable_profile L hmeas hpos hslow
    (summable_logPower_tail hβ)
  refine ⟨μ, hμ, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [heq, tendsto_natCast_atTop_atTop.eventually hpos] with n hn hLn
  change 1 = localMassCoefficient μ n / L n
  rw [hn, div_self hLn.ne']

end CriticalTrees.Cauchy
