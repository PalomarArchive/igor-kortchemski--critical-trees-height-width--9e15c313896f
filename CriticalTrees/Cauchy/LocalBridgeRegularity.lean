module

public import CriticalTrees.Cauchy.Centering
public import CriticalTrees.Probability.SlowVariationReciprocal
import Mathlib.Tactic

/-! # Local mass regularity for the bridge estimate

These estimates concern the increment mass `p(k) = μ(k+1)`. The extra unit
shift in the reference atom is retained explicitly.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Uniform regular variation of the offspring mass on every compact positive
multiplicative interval. -/
theorem local_mass_uniform_witness (μ : PMF ℕ) (L : ℝ → ℝ)
    (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {c d ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, c * x ≤ k → (k : ℝ) ≤ d * x →
      |(k : ℝ) ^ 2 * (μ k).toReal / L x - 1| < ε := by
  have hu := Probability.eventually_uniform_slowlyVarying_ratio hmeas hpos hL
    (b := d) hc hε
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  intro k hklo hkhi
  have hk0 : (0 : ℝ) < k := (mul_pos hc hx0).trans_le hklo
  have hk1 : 1 ≤ k := by exact_mod_cast (show 0 < k from Nat.cast_pos.mp hk0)
  have hr : (k : ℝ) / x ∈ Icc c d :=
    ⟨(le_div_iff₀ hx0).mpr hklo, (div_le_iff₀ hx0).mpr hkhi⟩
  have h := hx ((k : ℝ) / x) hr
  rw [div_mul_cancel₀ _ hx0.ne'] at h
  rw [hmass k hk1]
  convert h using 1
  field_simp

/-- A moving lattice atom has the expected regularly varying mass, with no
monotonicity assumption on the local probabilities. -/
theorem local_mass_along_factor (μ : PMF ℕ) (L : ℝ → ℝ)
    (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {α : Type*} {l : Filter α} {x : α → ℝ} {k : α → ℕ} {c : ℝ}
    (hx : Tendsto x l atTop) (hk : Tendsto (fun i => (k i : ℝ) / x i) l (𝓝 c))
    (hc : 0 < c) :
    Tendsto (fun i => (x i) ^ 2 * (μ (k i)).toReal / L (x i)) l (𝓝 (1 / c ^ 2)) := by
  have hLratio := Probability.slowlyVarying_ratio_of_tendsto_factor hmeas hpos hL hx hk hc
  have hcancel : (fun i => L (((k i : ℝ) / x i) * x i) / L (x i)) =ᶠ[l]
      (fun i => L (k i) / L (x i)) := by
    filter_upwards [hx.eventually_ne_atTop 0] with i hi
    rw [div_mul_cancel₀ _ hi]
  have hLratio' : Tendsto (fun i => L (k i) / L (x i)) l (𝓝 1) :=
    hLratio.congr' hcancel
  have hmain := hLratio'.div (hk.pow 2) (pow_ne_zero 2 hc.ne')
  apply hmain.congr'
  filter_upwards [hx.eventually_gt_atTop 0,
    hk.eventually (lt_mem_nhds hc)] with i hxi hki
  have hkpos : (0 : ℝ) < k i := (div_pos_iff.mp hki).resolve_right (by intro h; linarith)
    |>.1
  have hk1 : 1 ≤ k i := Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hkpos.ne')
  change (L (k i) / L (x i)) / (((k i : ℝ) / x i) ^ 2) = _
  rw [hmass _ hk1]
  field_simp

/-- Blueprint Lemma 1's local normalization, including the offspring unit shift. -/
theorem ceil_step_mass_tendsto (μ : PMF ℕ) (L : ℝ → ℝ)
    (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    Tendsto (fun x : ℝ => x ^ 2 * (μ (⌈x⌉₊ + 1)).toReal / L x) atTop (𝓝 1) := by
  have hratio : Tendsto (fun x : ℝ => ((⌈x⌉₊ + 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
    have h := (tendsto_nat_ceil_div_atTop (R := ℝ)).add (tendsto_inv_atTop_zero)
    simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero] using h
  simpa using local_mass_along_factor μ L hmeas hpos hL hmass tendsto_id hratio
    (by norm_num : (0 : ℝ) < 1)

end CriticalTrees.Cauchy
