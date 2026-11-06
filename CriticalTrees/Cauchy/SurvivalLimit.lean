module

public import CriticalTrees.Cauchy.ResidualRegularity
public import CriticalTrees.LocallyFinite.Normalization

/-! # Extinction and residual limits for the actual critical tree law -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Cauchy

theorem survival_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (survival μ) atTop (𝓝 0) := by
  have hmean : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := by
    rw [lintegral_countable']
    simpa [PMF.toMeasure_apply_singleton] using hm.le
  have hne' : μ.toMeasure {1} ≠ 1 := by
    simpa [PMF.toMeasure_apply_singleton] using hne
  have h := LocallyFinite.tendsto_iterate_offspringGF μ.toMeasure
  rw [LocallyFinite.bienaymeLaw_finiteVertices_eq_one μ.toMeasure hmean hne'] at h
  have hr := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  have hc := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  simpa only [ENNReal.toReal_one, sub_self, ← LocallyFinite.bienaymeLaw_extinctBy,
    ← survival_eq_one_sub_extinction, Function.comp_def] using hc

theorem ell_survival_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (fun n => ell μ (survival μ n)) atTop (𝓝 0) := by
  have hwithin : Tendsto (survival μ) atTop (nhdsWithin 0 (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨survival_tendsto_zero μ hm hne,
      Eventually.of_forall fun n => ⟨survival_nonneg μ n, survival_le_one μ n⟩⟩
  have hcont := continuousOn_ell μ hm 0 ⟨le_rfl, zero_le_one⟩
  simpa only [ell_zero, Function.comp_def] using hcont.tendsto.comp hwithin

end CriticalTrees.Cauchy
