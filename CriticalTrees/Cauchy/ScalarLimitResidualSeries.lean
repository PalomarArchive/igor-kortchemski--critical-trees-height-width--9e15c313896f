module

public import CriticalTrees.Cauchy.ScalarLimitDefinitions
public import CriticalTrees.Cauchy.ScalarLimitHistogram
public import CriticalTrees.Cauchy.ScalarLimitFloor
import Mathlib.Tactic

/-! # Exact series identities and the finite initial part of the scalar residual -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

noncomputable def positiveScalarAtom (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (n : ℝ) * (μ (k + 1)).toReal * scalarCompensator lam ((k : ℝ) / a n)

theorem summable_norm_positiveScalarAtom (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) (han : 0 < a n) :
    Summable (fun k => ‖positiveScalarAtom μ a n lam k‖) := by
  have hs : Summable (fun k : ℕ => (μ (k + 1)).toReal) :=
    (summable_nat_add_iff 1).2 (ENNReal.summable_toReal μ.tsum_coe_ne_top)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hs.mul_left ((n : ℝ) * (1 + lam)))
  intro k
  rw [positiveScalarAtom, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * (μ (k + 1)).toReal)]
  have hh := mul_le_mul_of_nonneg_left
    (scalarCompensator_bound hlam (div_nonneg (Nat.cast_nonneg k) han.le))
    (show 0 ≤ (n : ℝ) * (μ (k + 1)).toReal by positivity)
  nlinarith

theorem positiveScalarAtom_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Tendsto (fun n => positiveScalarAtom μ a n lam k) atTop (𝓝 0) := by
  have hat := ha.tendsto_atTop hμ
  have hu : Tendsto (fun n : ℕ => ((μ (k + 1)).toReal * lam ^ 2 * (k : ℝ) ^ 2) *
      ((n : ℝ) / a n ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ha.n_div_sq_tendsto_zero hμ).const_mul
      ((μ (k + 1)).toReal * lam ^ 2 * (k : ℝ) ^ 2)
  apply squeeze_zero_norm' _ hu
  filter_upwards [hat.eventually_gt_atTop 0, hat.eventually_ge_atTop (k : ℝ)] with n han hkn
  have hq := scalarCompensator_bound_small hlam.le
    (div_nonneg (Nat.cast_nonneg k) han.le) ((div_le_one han).2 hkn)
  rw [positiveScalarAtom, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * (μ (k + 1)).toReal)]
  calc
    _ ≤ (n : ℝ) * (μ (k + 1)).toReal * (lam ^ 2 * ((k : ℝ) / a n) ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

/-- A finite block of positive offspring atoms has vanishing contribution. -/
theorem lowScalarAtoms_tendsto_zero (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range M,
      if k + 1 < M then positiveScalarAtom μ a n lam k else 0) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range M,
      if k + 1 < M then positiveScalarAtom μ a n lam k else 0) atTop
      (𝓝 (∑ _k ∈ Finset.range M, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro k _
    by_cases hk : k + 1 < M
    · simpa only [ite_eq_left hk] using positiveScalarAtom_tendsto_zero μ hμ ha hlam k
    · simp only [ite_eq_right hk]
      exact tendsto_const_nhds
  simpa only [Finset.sum_const_zero] using hh

private theorem step_compensator_succ (a lam : ℝ) (ha : 0 < a) (k : ℕ) :
    Real.exp (-(lam / a) * (((k + 1 : ℕ) : ℝ) - 1)) - 1 +
      (lam / a) * (if |((k + 1 : ℕ) : ℝ) - 1| ≤ a then ((k + 1 : ℕ) : ℝ) - 1 else 0) =
        scalarCompensator lam ((k : ℝ) / a) := by
  have hk : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
  rw [hk, abs_of_nonneg (Nat.cast_nonneg k)]
  unfold scalarCompensator
  have hh : (k : ℝ) / a ≤ 1 ↔ (k : ℝ) ≤ a := div_le_one ha
  simp only [hh]
  split_ifs <;> ring_nf

/-- The original compensated expectation splits into the negative atom and
the summable positive-increment series. -/
theorem scalarLaplaceResidual_eq_atom_series (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) (han : 1 ≤ a n) :
    scalarLaplaceResidual μ a n lam =
      (n : ℝ) * (μ 0).toReal * (Real.exp (lam / a n) - 1 - lam / a n) +
        ∑' k : ℕ, positiveScalarAtom μ a n lam k := by
  let F : ℕ → ℝ := fun k => Real.exp (-(lam / a n) * ((k : ℝ) - 1)) - 1 +
    (lam / a n) * (if |(k : ℝ) - 1| ≤ a n then (k : ℝ) - 1 else 0)
  have hap : 0 < a n := zero_lt_one.trans_le han
  have hF0 : F 0 = Real.exp (lam / a n) - 1 - lam / a n := by simp [F, han]; ring
  have hFs (k : ℕ) : F (k + 1) = scalarCompensator lam ((k : ℝ) / a n) :=
    step_compensator_succ (a n) lam hap k
  have hi : Integrable F μ.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (max |F 0| (1 + lam))
    filter_upwards [] with k
    rw [Real.norm_eq_abs]
    cases k with
    | zero => exact le_max_left _ _
    | succ k => rw [hFs]; exact (scalarCompensator_bound hlam (by positivity)).trans (le_max_right _ _)
  have hsum : Summable (fun k : ℕ => (μ k).toReal * F k) := by
    have hs : Summable (fun k : ℕ => (μ k).toReal) := ENNReal.summable_toReal μ.tsum_coe_ne_top
    apply (summable_norm_iff.mp ?_)
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hs.mul_left (max |F 0| (1 + lam)))
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hb : |F k| ≤ max |F 0| (1 + lam) := by
      cases k with
      | zero => exact le_max_left _ _
      | succ k => rw [hFs]; exact (scalarCompensator_bound hlam (by positivity)).trans (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (μ k).toReal from ENNReal.toReal_nonneg)]
  change (n : ℝ) * ∫ k, F k ∂μ.toMeasure = _
  rw [μ.integral_eq_tsum F hi]
  simp only [smul_eq_mul]
  rw [hsum.tsum_eq_zero_add, hF0, mul_add]
  congr 1
  · ring
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [hFs]
    dsimp only [positiveScalarAtom]
    ring

end CriticalTrees.Cauchy
