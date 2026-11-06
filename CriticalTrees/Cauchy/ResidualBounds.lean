module

public import CriticalTrees.Cauchy.ResidualSeries
public import CriticalTrees.Cauchy.SurvivalRecurrence

/-! # Positive residuals and survival probabilities for non-unary critical laws -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

theorem zero_atom_lt_one (μ : PMF ℕ) (hm : Law.IsCritical μ) : (μ 0).toReal < 1 := by
  have hne : μ 0 ≠ 1 := by
    intro hone
    have hsupport := (μ.apply_eq_one_iff 0).mp hone
    have hz : ∀ j : ℕ, (j : ℝ≥0∞) * μ j = 0 := by
      intro j
      by_cases hj : j = 0
      · simp [hj]
      · have hp : μ j = 0 := by
          by_contra h
          have hmem : j ∈ μ.support := h
          rw [hsupport] at hmem
          exact hj (by simpa using hmem)
        simp [hp]
    have hzero : (∑' j : ℕ, (j : ℝ≥0∞) * μ j) = 0 := by simp only [hz, tsum_zero]
    exact one_ne_zero (hm.symm.trans hzero)
  have hlt : μ 0 < 1 := lt_of_le_of_ne (μ.coe_le_one 0) hne
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal (μ.apply_ne_top 0) ENNReal.one_ne_top).mpr hlt

theorem tailCoefficient_zero_pos (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    0 < tailCoefficient μ 0 := by
  obtain ⟨j, hj, hp⟩ := Law.exists_higher_atom_of_critical hm hne
  have hle : μ j ≤ μ.toMeasure {k : ℕ | 0 + 2 ≤ k} := by
    rw [← μ.toMeasure_apply_singleton j (measurableSet_singleton j)]
    apply measure_mono
    intro k hk
    change 0 + 2 ≤ k
    simpa only [Set.mem_singleton_iff.mp hk] using hj
  exact ENNReal.toReal_pos (ne_of_gt ((pos_iff_ne_zero.mpr hp).trans_le hle)) (measure_ne_top _ _)

theorem ell_pos (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {s : ℝ} (hs : 0 < s) (hsone : s ≤ 1) : 0 < ell μ s := by
  rw [ell_eq_tail_series μ hm hs.le hsone, (summable_residual_series μ hm hs.le hsone).tsum_eq_zero_add]
  have hfirst : 0 < tailCoefficient μ 0 * (1 - (1 - s) ^ (0 + 1)) := by
    simpa only [zero_add, pow_one, sub_sub_cancel] using
      mul_pos (tailCoefficient_zero_pos μ hm hne) hs
  exact add_pos_of_pos_of_nonneg hfirst (tsum_nonneg fun k =>
    mul_nonneg (tailCoefficient_nonneg μ (k + 1))
      (Probability.bernoulli_deficit_bounds (k + 1 + 1) hs.le hsone).1)

theorem survival_pos (μ : PMF ℕ) (hm : Law.IsCritical μ) (n : ℕ) : 0 < survival μ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [survival_succ]
    apply mul_pos ih
    have h := (ell_le_zero_atom μ hm (survival_nonneg μ n) (survival_le_one μ n)).trans_lt
      (zero_atom_lt_one μ hm)
    linarith

end CriticalTrees.Cauchy
