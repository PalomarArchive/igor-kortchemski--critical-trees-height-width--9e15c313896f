module

public import CriticalTrees.Cauchy.LocalBridgeRegularity
import Mathlib.Tactic

/-! # Uniform local regularity near the bridge centering -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Cauchy

private theorem ratio_sq_near_one {x j k η : ℝ} (hx : 0 < x)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hjlo : x ≤ j) (hjhi : j ≤ (1 + η) * x)
    (hklo : (1 - η) * x ≤ k) (hkhi : k ≤ (1 + 2 * η) * x) :
    0 ≤ j / k ∧ j / k ≤ 3 ∧ |(j / k) ^ 2 - 1| ≤ 16 * η := by
  have hkp : 0 < k := by nlinarith
  have hjp : 0 < j := hx.trans_le hjlo
  have hq0 : 0 ≤ j / k := (div_pos hjp hkp).le
  have hq3 : j / k ≤ 3 := (div_le_iff₀ hkp).mpr (by nlinarith)
  have hnum : |j - k| ≤ 2 * η * x := by
    rw [abs_le]
    constructor <;> nlinarith
  have hq : |j / k - 1| ≤ 4 * η := by
    rw [show j / k - 1 = (j - k) / k by field_simp, abs_div, abs_of_pos hkp]
    apply (div_le_iff₀ hkp).mpr
    have hh : 2 * η * x ≤ 4 * η * k := by
      have := mul_le_mul_of_nonneg_left hklo (by positivity : 0 ≤ 4 * η)
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - η) (by positivity : 0 ≤ η * x)]
    exact hnum.trans hh
  refine ⟨hq0, hq3, ?_⟩
  calc
    |(j / k) ^ 2 - 1| = |j / k - 1| * |j / k + 1| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ (4 * η) * 4 := by
      apply mul_le_mul hq _ (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (by linarith)]
      linarith
    _ = 16 * η := by ring

/-- Uniform local regularity in the form needed for the typical-set argument:
for fixed `η`, the eventual error is at most `16η + ε`, for every `ε > 0`.
Thus its limiting bound tends to zero with `η`. -/
theorem step_mass_ratio_uniform (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {η ε : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, |(k : ℝ) / x - 1| ≤ η →
      |(μ (k + 1)).toReal / (μ (⌈x⌉₊ + 1)).toReal - 1| ≤ 16 * η + ε := by
  obtain ⟨L, hm, hp, hL, hmass⟩ := hμ.2
  have hu := Probability.eventually_uniform_slowlyVarying_ratio hm hp hL
    (a := (1 / 3 : ℝ)) (b := 3) (by norm_num) (show 0 < ε / 9 by positivity)
  have hjtop : Tendsto (fun x : ℝ => ((⌈x⌉₊ + 1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro x
    change x ≤ ((⌈x⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil x]
  filter_upwards [hjtop.eventually hu, hjtop.eventually hp,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 / η)] with x hx hLj hx0 hxη
  intro k hk
  let j : ℝ := ((⌈x⌉₊ + 1 : ℕ) : ℝ)
  let q : ℝ := ((k + 1 : ℕ) : ℝ)
  have hjlo : x ≤ j := by dsimp [j]; push_cast; linarith [Nat.le_ceil x]
  have hjhi : j ≤ (1 + η) * x := by
    have := (div_le_iff₀ hη).mp hxη
    have := Nat.ceil_lt_add_one hx0.le
    dsimp [j]
    push_cast
    nlinarith
  have hband := abs_le.mp hk
  have hklo : (1 - η) * x ≤ q := by
    have := (le_div_iff₀ hx0).mp (show 1 - η ≤ (k : ℝ) / x by linarith [hband.1])
    dsimp [q]
    push_cast
    linarith
  have hkhi : q ≤ (1 + 2 * η) * x := by
    have := (div_le_iff₀ hx0).mp (show (k : ℝ) / x ≤ 1 + η by linarith [hband.2])
    have := (div_le_iff₀ hη).mp hxη
    dsimp [q]
    push_cast
    nlinarith
  have hjp : 0 < j := hx0.trans_le hjlo
  have hqp : 0 < q := by dsimp [q]; positivity
  have hfactor : q / j ∈ Icc (1 / 3 : ℝ) 3 := by
    constructor
    · apply (le_div_iff₀ hjp).mpr
      nlinarith
    · apply (div_le_iff₀ hjp).mpr
      nlinarith
  have huct := hx (q / j) hfactor
  change |L (q / j * j) / L j - 1| < ε / 9 at huct
  rw [div_mul_cancel₀ _ hjp.ne'] at huct
  obtain ⟨hjq0, hjq3, hsq⟩ := ratio_sq_near_one hx0 hη hηhalf hjlo hjhi hklo hkhi
  have hmassratio : (μ (k + 1)).toReal / (μ (⌈x⌉₊ + 1)).toReal =
      L q / L j * (j / q) ^ 2 := by
    rw [hmass _ (by omega), hmass _ (by omega)]
    change (L q / q ^ 2) / (L j / j ^ 2) = _
    field_simp
  rw [hmassratio]
  calc
    |L q / L j * (j / q) ^ 2 - 1| =
        |(L q / L j - 1) * (j / q) ^ 2 + ((j / q) ^ 2 - 1)| := by congr 1; ring
    _ ≤ |L q / L j - 1| * (j / q) ^ 2 + |(j / q) ^ 2 - 1| := by
      have h := abs_add_le ((L q / L j - 1) * (j / q) ^ 2) ((j / q) ^ 2 - 1)
      rw [abs_mul, abs_of_nonneg (sq_nonneg (j / q))] at h
      exact h
    _ ≤ (ε / 9) * 9 + 16 * η := by
      apply add_le_add _ hsq
      apply mul_le_mul huct.le _ (sq_nonneg _) (by positivity)
      nlinarith
    _ = 16 * η + ε := by ring

end CriticalTrees.Cauchy
