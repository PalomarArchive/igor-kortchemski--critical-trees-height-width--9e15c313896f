module

public import CriticalTrees.Cauchy.DTVLocProbability
import Mathlib.Tactic

/-! # Local-mass comparison on a centering-scale band -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

private theorem abs_mul_sub_one_le_three {u v r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : |u - 1| ≤ r) (hv : |v - 1| ≤ r) : |u * v - 1| ≤ 3 * r := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  rw [abs_le]
  constructor <;> nlinarith

private theorem abs_sq_sub_one_le_three {u r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : |u - 1| ≤ r) : |u ^ 2 - 1| ≤ 3 * r := by
  simpa only [pow_two] using abs_mul_sub_one_le_three hr0 hr1 hu hu

/-- Local masses at integer points in a sufficiently narrow relative band around the
centering scale have ratio arbitrarily close to one. -/
theorem eventually_localMass_ratio_on_centering_band (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |(k : ℝ) / centering μ a n - 1| ≤ η →
      |(μ k).toReal / (μ (⌈centering μ a n⌉₊ + 1)).toReal - 1| < δ := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  let ρ : ℝ := min (δ / 4) (1 / 4)
  let η : ℝ := ρ / 12
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη14 : η < 1 / 4 := by
    have hp : η ≤ 1 / 48 := by
      dsimp [η, ρ]
      have := min_le_right ((δ / 4)) (1 / 4)
      linarith
    linarith
  have hη48 : η ≤ 1 / 48 := by
    have hp := min_le_right (δ / 4) (1 / 4)
    dsimp [η, ρ]
    linarith
  have hb : Tendsto (centering μ a) atTop atTop :=
    centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hc : Tendsto (fun n => (⌈centering μ a n⌉₊ + 1 : ℕ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) (tendsto_nat_ceil_atTop.comp hb)
    exact Nat.le_add_right _ _
  have hcReal : Tendsto (fun n => ((⌈centering μ a n⌉₊ + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc
  have hu := hcReal.eventually (Probability.eventually_uniform_slowlyVarying_ratio
    hmeas hpos hL (a := (1 : ℝ) / 2) (b := (3 : ℝ) / 2) (by norm_num) hρ)
  refine ⟨η, hη, hη14, ?_⟩
  filter_upwards [hu, hb.eventually_gt_atTop 0, hb.eventually_ge_atTop (2 / η),
    hcReal.eventually hpos] with n hUn hbpos hb8 hcL
  intro k hkb
  let b : ℝ := centering μ a n
  let c : ℝ := (⌈b⌉₊ + 1 : ℕ)
  let x : ℝ := k
  change 0 < b at hbpos
  change 2 / η ≤ b at hb8
  change |x / b - 1| ≤ η at hkb
  have hbpos' : 0 < b := hbpos
  have hceilLower : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have hceilUpper : (⌈b⌉₊ : ℝ) < b + 1 := Nat.ceil_lt_add_one hbpos.le
  have hcb0 : 0 ≤ c - b := by dsimp [c]; push_cast; linarith
  have hcb2 : c - b ≤ 2 := by dsimp [c]; push_cast; linarith
  have hcpos : 0 < c := by positivity
  have hcb : |c - b| ≤ 2 := by rw [abs_of_nonneg hcb0]; exact hcb2
  have hηb : 2 ≤ η * b := by
    have hm := mul_le_mul_of_nonneg_right hb8 hη.le
    have heq : (2 / η) * η = 2 := by field_simp [hη.ne']
    nlinarith
  have hkb' : |x / b - 1| ≤ η := hkb
  have hkx : |x - b| ≤ η * b := by
    have hdiv : |(x - b) / b| ≤ η := by
      rw [show (x - b) / b = x / b - 1 by field_simp [hbpos.ne']]
      exact hkb'
    calc
      |x - b| = |(x - b) / b| * b := by
        rw [abs_div, abs_of_pos hbpos]
        field_simp [hbpos.ne']
      _ ≤ η * b := mul_le_mul_of_nonneg_right hdiv hbpos.le
  have hxpos : 0 < x := by
    have hlow : b - η * b ≤ x := by
      have hh := (abs_le.mp hkx).1
      linarith
    have hηb_small : η * b ≤ b / 4 := by
      calc
        η * b ≤ (1 / 4) * b := mul_le_mul_of_nonneg_right hη14.le hbpos.le
        _ = b / 4 := by ring
    linarith
  have hck : |c - x| ≤ 2 * η * b := by
    calc
      |c - x| = |(c - b) - (x - b)| := by congr 1; ring
      _ ≤ |c - b| + |x - b| := abs_sub _ _
      _ ≤ 2 + η * b := add_le_add hcb hkx
      _ ≤ 2 * η * b := by nlinarith
  have hcscale : |c / x - 1| ≤ 4 * η := by
    rw [show c / x - 1 = (c - x) / x by field_simp [hxpos.ne'], abs_div, abs_of_pos hxpos]
    apply (div_le_iff₀ hxpos).2
    have hxlow : (3 / 4 : ℝ) * b ≤ x := by
      have hlow := (abs_le.mp hkx).1
      have hs : η * b ≤ b / 4 := by
        calc
          η * b ≤ (1 / 4) * b := mul_le_mul_of_nonneg_right hη14.le hbpos.le
          _ = b / 4 := by ring
      calc
        (3 / 4 : ℝ) * b = b - b / 4 := by ring
        _ ≤ b - η * b := sub_le_sub_left hs b
        _ ≤ x := by linarith
    calc
      |c - x| ≤ 2 * η * b := hck
      _ ≤ 4 * η * x := by nlinarith [mul_pos hη hbpos]
  have hcscaleρ : |c / x - 1| ≤ ρ / 3 := by
    apply hcscale.trans
    dsimp [η]
    nlinarith
  have hsquare : |(c / x) ^ 2 - 1| ≤ ρ := by
    apply (abs_sq_sub_one_le_three (by positivity) (by
      have : ρ / 3 ≤ 1 / 3 := by linarith
      linarith) hcscaleρ).trans
    nlinarith
  have hkBand : x / c ∈ Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2) := by
    have hcs := abs_le.mp hcscale
    have hclow : (2 / 3 : ℝ) ≤ c / x := by
      have hηsmall : 4 * η < 1 / 3 := by linarith
      linarith
    have hcupp : c / x ≤ 2 := by
      have hηsmall : 4 * η < 1 / 3 := by linarith
      linarith
    constructor
    · rw [le_div_iff₀ hcpos]
      have hupp := (div_le_iff₀ hxpos).mp hcupp
      nlinarith
    · rw [div_le_iff₀ hcpos]
      have hlow := (le_div_iff₀ hxpos).mp hclow
      nlinarith
  have hkBand' : x / c ∈ Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2) := hkBand
  have hLratio := hUn (x / c) hkBand'
  have hkc : x / c * c = x := div_mul_cancel₀ _ hcpos.ne'
  rw [hkc] at hLratio
  have hkposNat : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < (k : ℝ) by exact hxpos)
  have hk1 : 1 ≤ k := hkposNat
  have hcNat1 : 1 ≤ ⌈b⌉₊ + 1 := by omega
  rw [hmass k hk1, hmass (⌈b⌉₊ + 1) hcNat1]
  have hLx : 0 < L x := by
    have hLfrom := hUn (x / c) hkBand'
    rw [hkc] at hLfrom
    by_contra hn
    have hnonpos : L x ≤ 0 := le_of_not_gt hn
    have hdivnonpos : L x / L c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnonpos hcL.le
    have hh := (abs_lt.mp hLratio).1
    change L x / L c ≤ 0 at hdivnonpos
    change -ρ < L x / L c - 1 at hh
    linarith
  have hmeq : (L x / x ^ 2) / (L c / c ^ 2) = (L x / L c) * (c / x) ^ 2 := by
    field_simp [hLx.ne', hcL.ne', hxpos.ne', hcpos.ne']
  rw [hmeq]
  have hprod := abs_mul_sub_one_le_three hρ.le hρ1 hLratio.le hsquare
  have hρδ : ρ ≤ δ / 4 := min_le_left _ _
  linarith

end CriticalTrees.Cauchy
