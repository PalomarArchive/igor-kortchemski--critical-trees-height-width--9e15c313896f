module

public import CriticalTrees.Cauchy.LocalBridgeSplit
public import CriticalTrees.Cauchy.LocalBridgeConcentration
public import CriticalTrees.Cauchy.LocalBridgeRate
public import CriticalTrees.Cauchy.LocalBridgeRegularity
public import CriticalTrees.LocallyFinite.WalkLaw
import Mathlib.Tactic

/-! # Bridges with no large increment are negligible -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- The bridge event with every increment at most the stated cutoff. -/
def noLargeBridgeEvent (n : ℕ) (y : ℝ) : Set (Fin n → ℕ) :=
  countBridges n ∩ {ω | ∀ i, (ω i : ℝ) - 1 ≤ y}

/-- The bridge event with at least one increment above the stated cutoff. -/
def largeBridgeEvent (n : ℕ) (y : ℝ) : Set (Fin n → ℕ) :=
  countBridges n ∩ {ω | ∃ i, y < (ω i : ℝ) - 1}

/-- Exact agreement between the offspring-count and centered-walk bridge events. -/
theorem countBridges_eq_walk_event (n : ℕ) :
    countBridges n = {ω : Fin n → ℕ | ∑ i, ((ω i : ℤ) - 1) = -1} := by
  ext ω
  simp only [countBridges, mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hs : (∑ i, (ω i : ℤ)) = ((∑ i, ω i : ℕ) : ℤ) := by push_cast; rfl
  rw [hs]
  omega

/-- An eventual quantitative no-large-jump bound. The constant absorbs the
coarse uniform quantile comparison used for the two block lengths. -/
theorem no_large_bridge_bound (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ((Measure.pi fun _ : Fin n => μ.toMeasure)
        (noLargeBridgeEvent n (centering μ a n / 64))).toReal ≤
          C / a n * ((n : ℝ) * L (centering μ a n) / centering μ a n) ^ 8 := by
  obtain ⟨C, hC, hconc⟩ := walk_concentration_comparable μ hμ ha
  have hblock := no_large_block_bound μ hμ L hmeas hpos hL hmass ha
  refine ⟨2 * C * Real.exp 512, by positivity, ?_⟩
  filter_upwards [hconc, hblock, (ha.tendsto_atTop hμ).eventually_gt_atTop 0,
    eventually_ge_atTop (2 : ℕ)] with n hcn hbn han hn2
  let m := n / 2
  let l := n - m
  have hsum : m + l = n := by dsimp [m, l]; omega
  have hm : n ≤ 3 * m := by dsimp [m]; omega
  have hl : n ≤ 3 * l := by dsimp [m, l]; omega
  have hmn : m ≤ n := by omega
  have hln : l ≤ n := by omega
  have hsplit := split_no_large_probability_le μ m l (centering μ a n / 64)
    (C / a n) (C / a n) (by positivity) (by positivity) (hcn m hm) (hcn l hl)
  rw [hsum] at hsplit
  have hmblock := hbn m hm hmn
  have hlblock := hbn l hl hln
  have hevent : noLargeBridgeEvent n (centering μ a n / 64) =
      {ω : Fin n → ℕ | ∑ i, ((ω i : ℤ) - 1) = -1 ∧
        ∀ i, (ω i : ℝ) - 1 ≤ centering μ a n / 64} := by
    rw [noLargeBridgeEvent, countBridges_eq_walk_event]
    rfl
  rw [hevent]
  apply hsplit.trans
  have hm' := mul_le_mul_of_nonneg_left hmblock (by positivity : 0 ≤ C / a n)
  have hl' := mul_le_mul_of_nonneg_left hlblock (by positivity : 0 ≤ C / a n)
  exact (add_le_add hm' hl').trans_eq (by ring)

/-- Blueprint Lemma 4: the bridge probability without an increment above
`b_n / 64`, divided by `n p(ceil b_n)`, tends to zero. -/
theorem bridge_no_large_jump (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ =>
      ((Measure.pi fun _ : Fin n => μ.toMeasure)
        (noLargeBridgeEvent n (centering μ a n / 64))).toReal /
          ((n : ℝ) * (μ (⌈centering μ a n⌉₊ + 1)).toReal)) atTop (𝓝 0) := by
  obtain ⟨L, hm, hp, hL, hmass⟩ := hμ.2
  obtain ⟨C, hC, hbound⟩ := no_large_bridge_bound μ hμ L hm hp hL hmass ha
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hnorm := (ceil_step_mass_tendsto μ L hm hp hL hmass).comp hbt
  have hrate := bridge_rate_seventh_mul_scale_tendsto_zero μ hμ L hm hp hL hmass ha
  have hlim := (hrate.const_mul C).div hnorm (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_zero, zero_div] at hlim
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun n => div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  · filter_upwards [hbound, (ha.tendsto_atTop hμ).eventually_gt_atTop 0,
      hbt.eventually_gt_atTop 0, hbt.eventually hp, eventually_gt_atTop (0 : ℕ),
      hnorm.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn han hbn hLn hn0 hpn
    let b := centering μ a n
    let p := (μ (⌈b⌉₊ + 1)).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : 0 < p := by
      by_contra h
      have hpz : p = 0 := le_antisymm (le_of_not_gt h) hp0
      change 0 < b ^ 2 * p / L b at hpn
      rw [hpz] at hpn
      simp at hpn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hden : 0 < (n : ℝ) * p := mul_pos hnR hp1
    have hle := div_le_div_of_nonneg_right hn hden.le
    apply hle.trans_eq
    change C / a n * ((n : ℝ) * L b / b) ^ 8 / ((n : ℝ) * p) =
      C * (((n : ℝ) * L b / b) ^ 7 * (b / a n)) / (b ^ 2 * p / L b)
    field_simp

end CriticalTrees.Cauchy
