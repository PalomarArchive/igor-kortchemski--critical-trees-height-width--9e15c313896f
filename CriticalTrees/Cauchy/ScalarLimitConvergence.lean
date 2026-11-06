module

public import CriticalTrees.Cauchy.ScalarLimitResidual
public import CriticalTrees.Cauchy.ScalarLimitResidualSeries
import Mathlib.Tactic

/-! # Laplace convergence with the printed Cauchy centering -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

theorem scalar_positive_series_split (μ : PMF ℕ) (a : ℕ → ℝ) (M n : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) (han : 0 < a n) :
    (∑' k : ℕ, positiveScalarAtom μ a n lam k) =
      (∑ k ∈ Finset.range M, if k + 1 < M then positiveScalarAtom μ a n lam k else 0) +
        ∫ x in Ioi (0 : ℝ), highScalarHistogram μ a M n lam x := by
  let lo : ℕ → ℝ := fun k => if k + 1 < M then positiveScalarAtom μ a n lam k else 0
  let hi : ℕ → ℝ := fun k => if M ≤ k + 1 then positiveScalarAtom μ a n lam k else 0
  have hs := summable_norm_positiveScalarAtom μ a n hlam han
  have hslo : Summable (fun k => ‖lo k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
    intro k
    dsimp [lo]
    split_ifs <;> simp
  have hshi : Summable (fun k => ‖hi k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
    intro k
    dsimp [hi]
    split_ifs <;> simp
  have heq : highScalarHistogram μ a M n lam =
      (fun x : ℝ => a n * hi ⌊x * a n⌋₊) := by
    funext x
    dsimp [highScalarHistogram, hi, positiveScalarAtom]
    split_ifs <;> ring
  rw [heq, integral_scaled_nat_floor_of_summable_norm hi hshi han]
  have hlo : (∑' k, lo k) = ∑ k ∈ Finset.range M, lo k := by
    apply tsum_eq_sum
    intro k hk
    have hkM : M ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    simp only [lo, ite_eq_right (show ¬k + 1 < M by omega)]
  change (∑' k, positiveScalarAtom μ a n lam k) = (∑ k ∈ Finset.range M, lo k) + ∑' k, hi k
  rw [← hlo, ← Summable.tsum_add (summable_norm_iff.mp hslo) (summable_norm_iff.mp hshi)]
  apply tsum_congr
  intro k
  dsimp only [lo, hi]
  by_cases hk : k + 1 < M
  · simp [hk, show ¬M ≤ k + 1 by omega]
  · simp [hk, show M ≤ k + 1 by omega]

/-- The actual compensated discrete residual converges to the evaluated
index-one Lévy integral. -/
theorem scalarLaplaceResidual_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => scalarLaplaceResidual μ a n lam) atTop
      (𝓝 (lam * Real.log lam + (Real.eulerMascheroniConstant - 1) * lam)) := by
  obtain ⟨M, _, hhigh⟩ := exists_highScalarHistogram_integral_tendsto μ hμ ha hlam
  have hh := ((scalar_negative_atom_tendsto_zero μ hμ ha hlam).add
    (lowScalarAtoms_tendsto_zero μ hμ ha hlam M)).add hhigh
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [(ha.tendsto_atTop hμ).eventually_ge_atTop 1] with n han
  rw [scalarLaplaceResidual_eq_atom_series μ a n hlam.le han,
    scalar_positive_series_split μ a M n hlam.le (zero_lt_one.trans_le han)]
  ring

/-- Convergence of the log-Laplace transforms under the printed centering. -/
theorem scalar_logLaplace_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => Real.log
      (∫ z, Real.exp (-lam * z) ∂centeredScalarLaw μ a (centering μ a) n)) atTop
      (𝓝 (lam * Real.log lam + (Real.eulerMascheroniConstant - 1) * lam)) := by
  have hh := (scalar_logLaplace_sub_residual_tendsto_zero μ hμ ha hlam).add
    (scalarLaplaceResidual_tendsto μ hμ ha hlam)
  simpa only [zero_add, sub_add_cancel] using hh

/-- Convergence of every positive Laplace transform, with the exact shift
forced by the printed truncated centering. -/
theorem scalar_laplace_tendsto (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => ∫ z, Real.exp (-lam * z) ∂centeredScalarLaw μ a (centering μ a) n)
      atTop (𝓝 (Real.exp (lam * Real.log lam + (Real.eulerMascheroniConstant - 1) * lam))) := by
  have hh := (Real.continuous_exp.tendsto _).comp (scalar_logLaplace_tendsto μ hμ ha hlam)
  apply hh.congr'
  filter_upwards [(ha.tendsto_atTop hμ).eventually_gt_atTop 0] with n han
  dsimp only [Function.comp_def]
  apply Real.exp_log
  rw [integral_centeredScalarLaw_exp]
  exact mul_pos (Real.exp_pos _) (pow_pos (stepLaplace_pos μ (div_nonneg hlam.le han.le)) _)

end CriticalTrees.Cauchy
