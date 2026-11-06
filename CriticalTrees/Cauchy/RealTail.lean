module

public import CriticalTrees.Cauchy.TailKaramata
public import CriticalTrees.Cauchy.ScaleSequences
public import CriticalTrees.Probability.SlowVariationMovingRatio
import Mathlib.Tactic

/-! # Upper tails at real thresholds -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The walk-increment tail is the offspring tail shifted by one. -/
theorem stepTail_eq_offspringTail (μ : PMF ℕ) (x : ℝ) :
    stepTail μ x = offspringTail μ (x + 1) := by
  unfold stepTail offspringTail
  rw [show {k : ℕ | x ≤ (k : ℝ) - 1} = {k : ℕ | x + 1 ≤ (k : ℝ)} by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith]

/-- A real offspring tail is the corresponding integer tail at its ceiling. -/
theorem offspringTail_eq_nat_ceil (μ : PMF ℕ) (x : ℝ) :
    offspringTail μ x = (μ.toMeasure {k : ℕ | Nat.ceil x ≤ k}).toReal := by
  unfold offspringTail
  congr 2
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    exact_mod_cast Nat.ceil_le.mpr h
  · intro h
    exact Nat.ceil_le.mp (by exact_mod_cast h)

/-- The real-threshold Karamata asymptotic follows from the integer asymptotic,
slow variation, and the harmless ceiling displacement. -/
theorem offspringTail_mul_div_tendsto_one (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    Tendsto (fun x : ℝ => x * offspringTail μ x / L x) atTop (𝓝 1) := by
  have hceilTop : Tendsto (fun x : ℝ => (Nat.ceil x : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_nat_ceil_atTop (α := ℝ))
  have hnat := (tail_probability_ratio_tendsto_one μ L hmeas hpos hL hmass).comp
    (tendsto_nat_ceil_atTop (α := ℝ))
  have hceilInv : Tendsto (fun x : ℝ => x / (Nat.ceil x : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      (tendsto_nat_ceil_div_atTop (R := ℝ)).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hLratio : Tendsto (fun x : ℝ => L (Nat.ceil x : ℝ) / L x) atTop (𝓝 1) := by
    have h := Probability.slowlyVarying_ratio_of_tendsto_factor hmeas hpos hL tendsto_id
      (tendsto_nat_ceil_div_atTop (R := ℝ)) zero_lt_one
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change L ((Nat.ceil x : ℝ) / x * x) / L x = L (Nat.ceil x : ℝ) / L x
    rw [div_mul_cancel₀ _ hx.ne']
  have hmain := hnat.mul (hceilInv.mul hLratio)
  simp only [Function.comp_def, one_mul] at hmain
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos, hceilTop.eventually hpos] with x hx hLx hLceil
  rw [offspringTail_eq_nat_ceil]
  have hceil0 : (Nat.ceil x : ℝ) ≠ 0 := by
    exact (lt_of_lt_of_le hx (Nat.le_ceil x)).ne'
  field_simp [hx.ne', hLx.ne', hLceil.ne', hceil0]

/-- The shifted real-threshold asymptotic for walk-increment tails. -/
theorem stepTail_mul_div_tendsto_one (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    Tendsto (fun x : ℝ => x * stepTail μ x / L x) atTop (𝓝 1) := by
  have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hbase := (offspringTail_mul_div_tendsto_one μ L hmeas hpos hL hmass).comp hshift
  have hxdiv : Tendsto (fun x : ℝ => x / (x + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => (x + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hshift
    have h : Tendsto (fun x : ℝ => 1 - (x + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne', (by linarith : x + 1 ≠ 0)]
    ring
  have hratio : Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hLratio : Tendsto (fun x : ℝ => L (x + 1) / L x) atTop (𝓝 1) := by
    have h := Probability.slowlyVarying_ratio_of_tendsto_factor hmeas hpos hL
      tendsto_id hratio zero_lt_one
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change L ((x + 1) / x * x) / L x = L (x + 1) / L x
    rw [div_mul_cancel₀ _ hx.ne']
  have hmain := hbase.mul (hxdiv.mul hLratio)
  simp only [Function.comp_def, one_mul] at hmain
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos, hshift.eventually hpos] with x hx hLx hLshift
  rw [stepTail_eq_offspringTail]
  field_simp [hx.ne', (by linarith : x + 1 ≠ 0), hLx.ne', hLshift.ne']

/-- Upper offspring tails have regularly varying index minus one. -/
theorem offspringTail_ratio_tendsto (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ => offspringTail μ (lam * x) / offspringTail μ x) atTop (𝓝 lam⁻¹) := by
  have hscale : Tendsto (fun x : ℝ => lam * x) atTop atTop := tendsto_id.const_mul_atTop hlam
  have hbase := offspringTail_mul_div_tendsto_one μ L hmeas hpos hL hmass
  have hscaled := hbase.comp hscale
  have hLratio := hL lam hlam
  have hmain := ((hscaled.div hbase (one_ne_zero : (1 : ℝ) ≠ 0)).mul hLratio).mul
    (tendsto_const_nhds (x := lam⁻¹))
  simp only [Function.comp_def, one_div, inv_one, one_mul] at hmain
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos, hscale.eventually hpos,
    hbase.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)] with x hx hLx hLlam hbase_ne
  have htail : offspringTail μ x ≠ 0 := by
    intro hzero
    apply hbase_ne
    simp [hzero]
  change (lam * x * offspringTail μ (lam * x) / L (lam * x)) /
      (x * offspringTail μ x / L x) * (L (lam * x) / L x) * lam⁻¹ = _
  field_simp [hx.ne', hlam.ne', hLx.ne', hLlam.ne', htail]

end CriticalTrees.Cauchy
