module

public import CriticalTrees.Cauchy.InverseLogLimit
public import CriticalTrees.Probability.MonotoneSublinear

/-! # The inverse logarithmic estimate along real times -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

/-- A real-time form of the verified integer logarithmic estimate, useful for
height thresholds with arbitrary real scale parameters. -/
theorem inverse_log_div_tendsto_zero_real (μ : PMF ℕ)
    (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (fun x : ℝ => Real.log (inverseSurvivalScale μ x) / x) atTop (𝓝 0) := by
  have hmono : MonotoneOn (fun x => -Real.log (inverseSurvivalScale μ x)) (Set.Ici 0) := by
    intro x hx y hy hxy
    exact neg_le_neg (Real.log_le_log (inverseSurvivalScale_mem μ y).1
      ((strictAntiOn_inverseSurvivalScale μ hm hne).antitoneOn hx hy hxy))
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ -Real.log (inverseSurvivalScale μ x) := by
    intro x _
    exact neg_nonneg.mpr (Real.log_nonpos (inverseSurvivalScale_mem μ x).1.le
      (inverseSurvivalScale_mem μ x).2)
  have hseq : Tendsto (fun n : ℕ => -Real.log (inverseSurvivalScale μ n) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [neg_div, neg_zero] using (inverse_log_div_tendsto_zero μ hm hne).neg
  have hreal := Probability.tendsto_div_self_zero_of_monotone_nat hmono hnonneg hseq
  simpa only [neg_div, neg_neg, neg_zero] using hreal.neg

end CriticalTrees.Cauchy
