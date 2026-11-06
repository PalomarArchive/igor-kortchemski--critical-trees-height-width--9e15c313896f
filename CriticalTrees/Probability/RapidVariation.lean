module

public import CriticalTrees.StableTrees.Defs
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! # Rapid variation of an inverse of a slowly varying scale -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- Dilating the argument of an increasing left inverse of a slowly varying
function by a factor greater than one sends the ratio to infinity. -/
theorem tendsto_inverse_ratio_atTop_of_one_lt {V G : ℝ → ℝ}
    (hV : StableTrees.SlowlyVarying V) (hVmono : MonotoneOn V (Set.Ici 1))
    (hVG : ∀ y : ℝ, 0 ≤ y → V (G y) = y) (hG : Tendsto G atTop atTop)
    {a : ℝ} (ha : 1 < a) :
    Tendsto (fun y : ℝ => G (a * y) / G y) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  let K := max B 1 + 1
  have hK : 1 < K := by
    have h := le_max_right B 1
    dsimp [K]
    linarith
  have hBK : B ≤ K := by dsimp [K]; linarith [le_max_left B 1]
  have hratio : Tendsto (fun y : ℝ => V (K * G y) / V (G y)) atTop (𝓝 1) := by
    simpa only [Function.comp_def] using (hV K (zero_lt_one.trans hK)).comp hG
  have hGa : Tendsto (fun y : ℝ => G (a * y)) atTop atTop :=
    hG.comp (tendsto_id.const_mul_atTop (zero_lt_one.trans ha))
  filter_upwards [hratio.eventually (eventually_lt_nhds (show 1 < a by linarith)),
    hG.eventually_ge_atTop 1, hGa.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with y hy hGy hGay hy1
  have hy0 : 0 ≤ y := zero_le_one.trans hy1
  have hGpos : 0 < G y := zero_lt_one.trans_le hGy
  have hVpos : 0 < V (G y) := by rw [hVG y hy0]; exact zero_lt_one.trans_le hy1
  have hVa : V (G (a * y)) = a * y := hVG _ (mul_nonneg (zero_le_one.trans ha.le) hy0)
  have hVy : V (G y) = y := hVG y hy0
  have hKV : V (K * G y) < V (G (a * y)) := by
    calc
      V (K * G y) < a * V (G y) := (div_lt_iff₀ hVpos).mp hy
      _ = a * y := by rw [hVy]
      _ = V (G (a * y)) := hVa.symm
  have hKG : K * G y ≤ G (a * y) := by
    by_contra hnot
    have hlt : G (a * y) < K * G y := lt_of_not_ge hnot
    have hmem : K * G y ∈ Set.Ici (1 : ℝ) := by
      calc
        1 ≤ K := hK.le
        _ = K * 1 := by ring
        _ ≤ K * G y := mul_le_mul_of_nonneg_left hGy (zero_le_one.trans hK.le)
    exact (not_le_of_gt hKV) (hVmono hGay hmem hlt.le)
  have hle : K ≤ G (a * y) / G y := (le_div_iff₀ hGpos).mpr (by simpa using hKG)
  exact hBK.trans hle

/-- Dilating the argument of an increasing left inverse of a slowly varying
function by a factor between zero and one sends the ratio to zero. -/
theorem tendsto_inverse_ratio_zero_of_lt_one {V G : ℝ → ℝ}
    (hV : StableTrees.SlowlyVarying V) (hVmono : MonotoneOn V (Set.Ici 1))
    (hVG : ∀ y : ℝ, 0 ≤ y → V (G y) = y) (hG : Tendsto G atTop atTop)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun y : ℝ => G (a * y) / G y) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro B hB
    filter_upwards [hG.eventually_ge_atTop 1,
      (hG.comp (tendsto_id.const_mul_atTop ha)).eventually_ge_atTop 0] with y hGy hGay
    exact hB.trans_le (div_nonneg hGay (zero_le_one.trans hGy))
  · intro B hB
    let K := min (B / 2) (a / 2)
    have hK : 0 < K := lt_min (half_pos hB) (half_pos ha)
    have hKa : K < a := (min_le_right _ _).trans_lt (half_lt_self ha)
    have hKB : K < B := (min_le_left _ _).trans_lt (half_lt_self hB)
    have hratio : Tendsto (fun y : ℝ => V (K * G y) / V (G y)) atTop (𝓝 1) := by
      simpa only [Function.comp_def] using (hV K hK).comp hG
    have hGa : Tendsto (fun y : ℝ => G (a * y)) atTop atTop :=
      hG.comp (tendsto_id.const_mul_atTop ha)
    filter_upwards [hratio.eventually (eventually_gt_nhds (show a < 1 by exact ha1)),
      hG.eventually_ge_atTop 1, hGa.eventually_ge_atTop 1,
      (hG.const_mul_atTop hK).eventually_ge_atTop 1,
      eventually_ge_atTop (1 : ℝ)] with y hy hGy hGay hKGy hy1
    have hy0 : 0 ≤ y := zero_le_one.trans hy1
    have hGpos : 0 < G y := zero_lt_one.trans_le hGy
    have hVpos : 0 < V (G y) := by rw [hVG y hy0]; exact zero_lt_one.trans_le hy1
    have hVa : V (G (a * y)) = a * y := hVG _ (mul_nonneg ha.le hy0)
    have hVy : V (G y) = y := hVG y hy0
    have hKV : V (G (a * y)) < V (K * G y) := by
      calc
        V (G (a * y)) = a * y := hVa
        _ = a * V (G y) := by rw [hVy]
        _ < V (K * G y) := (lt_div_iff₀ hVpos).mp hy
    have hKG : G (a * y) ≤ K * G y := by
      by_contra hnot
      have hlt : K * G y < G (a * y) := lt_of_not_ge hnot
      have hmem : K * G y ∈ Set.Ici (1 : ℝ) := hKGy
      exact (not_le_of_gt hKV) (hVmono hmem hGay hlt.le)
    calc
      G (a * y) / G y ≤ K := (div_le_iff₀ hGpos).mpr hKG
      _ < B := hKB

end CriticalTrees.Probability
