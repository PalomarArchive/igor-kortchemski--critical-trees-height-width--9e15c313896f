module

public import CriticalTrees.Cauchy.ScaleBridges
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Endpoint limits of the PGF residual and its integral scale -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

theorem ellStar_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ) :
    Tendsto (ellStar μ) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝[Set.Icc (0 : ℝ) 1] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact ⟨one_div_nonneg.mpr (zero_le_one.trans hx), by
        simpa using one_div_le_one_div_of_le zero_lt_one hx⟩
  have hc := continuousOn_ell μ hm 0 (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  change Tendsto (fun x : ℝ => ell μ (1 / x)) atTop (𝓝 0)
  simpa only [ell_zero, Function.comp_def] using hc.tendsto.comp hinv

theorem scaleIntegral_tendsto_atTop (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (scaleIntegral μ) atTop atTop := by
  have hb : 0 < (μ 0).toReal := by
    simpa only [ell_one] using ell_pos μ hm hne zero_lt_one le_rfl
  have hlog := Real.tendsto_log_atTop.atTop_div_const hb
  apply tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hspos : 0 < 1 / x := one_div_pos.mpr hxpos
  have hsone : 1 / x ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hx
  have hbnd := survivalScale_log_lower μ hm hne ⟨hspos, hsone⟩
  rw [survivalScale_eq_scaleIntegral μ hm hne (1 / x) hspos hsone] at hbnd
  simpa only [one_div, inv_inv, Real.log_inv, neg_neg] using hbnd

end CriticalTrees.Cauchy
