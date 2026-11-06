module

public import CriticalTrees.Cauchy.Quantile
public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic

/-! # Existence of increment quantiles for local Cauchy laws -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

private theorem stepTail_natCast_tendsto_zero (μ : PMF ℕ) :
    Tendsto (fun N : ℕ => stepTail μ N) atTop (𝓝 0) := by
  let s : ℕ → Set ℕ := fun N => {k | N ≤ k}
  have hsmeas : ∀ N, NullMeasurableSet (s N) μ.toMeasure :=
    fun N => (Set.to_countable _).measurableSet.nullMeasurableSet
  have hsanti : Antitone s := by
    intro M N hMN k hk
    exact hMN.trans hk
  have hsinter : ⋂ N, s N = ∅ := by
    ext k
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    push Not
    exact ⟨k + 1, by simp [s]⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ.toMeasure) hsmeas hsanti ⟨0, measure_ne_top _ _⟩
  rw [hsinter, measure_empty] at hlim
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hlim.comp (tendsto_add_atTop_nat 1))
  apply hreal.congr'
  filter_upwards [] with N
  simp only [Function.comp_apply]
  unfold stepTail
  congr 2
  ext k
  simp only [Set.mem_ofPred_eq, s]
  constructor
  · intro hk
    have hcast : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := (Nat.cast_le (α := ℝ)).mpr hk
    norm_num at hcast
    linarith
  · intro hk
    have hnat : N + 1 ≤ k := by
      apply (Nat.cast_le (α := ℝ)).mp
      norm_num
      linarith
    exact hnat


private theorem stepTail_ratio_of_ratio_one {c d : ℕ → ℝ} (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    (hc : Tendsto c atTop atTop) (hd : Tendsto d atTop atTop)
    (hcd : Tendsto (fun n => c n / d n) atTop (𝓝 1)) :
    Tendsto (fun n => stepTail μ (c n) / stepTail μ (d n)) atTop (𝓝 1) := by
  have hK := stepTail_mul_div_tendsto_one μ L hmeas hpos hL hmass
  have hLratio := Probability.slowlyVarying_ratio_of_tendsto_factor hmeas hpos hL hd hcd zero_lt_one
  have hdc : Tendsto (fun n => d n / c n) atTop (𝓝 1) := by
    have h := hcd.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa only [inv_div, inv_one] using h
  have hmain := ((hK.comp hc).div (hK.comp hd) (one_ne_zero : (1 : ℝ) ≠ 0)).mul
    (hLratio.mul hdc)
  simp only [Function.comp_def, one_div, inv_one, one_mul] at hmain
  apply hmain.congr'
  filter_upwards [hc.eventually_gt_atTop 0, hd.eventually_gt_atTop 0,
    hc.eventually hpos, hd.eventually hpos] with n hcn hdn hLcn hLdn
  have htpc := hμ.stepTail_pos (c n)
  have htpd := hμ.stepTail_pos (d n)
  have hcdeq : c n / d n * d n = c n := div_mul_cancel₀ _ hdn.ne'
  rw [hcdeq]
  change (c n * stepTail μ (c n) / L (c n) /
      (d n * stepTail μ (d n) / L (d n))) *
    (L (c n) / L (d n) * (d n / c n)) = stepTail μ (c n) / stepTail μ (d n)
  field_simp [hcn.ne', hdn.ne', hLcn.ne', hLdn.ne', htpc.ne', htpd.ne']

theorem stepQuantileIndexWitness (μ : PMF ℕ) (n : ℕ) :
    ∃ k : ℕ, (n : ℝ) * stepTail μ k ≤ 1 := by
  have h := (stepTail_natCast_tendsto_zero μ).eventually (Iio_mem_nhds
    (show (0 : ℝ) < 1 / (n + 1 : ℕ) by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, ?_⟩
  have hNn := hN N le_rfl
  have hn : (n : ℝ) ≤ n + 1 := by norm_num
  have hnonneg : 0 ≤ stepTail μ N := ENNReal.toReal_nonneg
  have hle : (n : ℝ) * stepTail μ N ≤ (n + 1 : ℕ) * stepTail μ N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hnonneg
  have hlt : (n + 1 : ℕ) * stepTail μ N < 1 := by
    calc
      (n + 1 : ℕ) * stepTail μ N < (n + 1 : ℕ) * (1 / (n + 1 : ℕ)) :=
        mul_lt_mul_of_pos_left (by simpa only [Nat.cast_add, Nat.cast_one] using hNn)
          (by positivity)
      _ = 1 := by field_simp
  exact hle.trans hlt.le

/-- The least natural threshold whose walk-increment tail is at most `1 / n`. -/
noncomputable def stepQuantileIndex (μ : PMF ℕ) (n : ℕ) : ℕ :=
  Nat.find (stepQuantileIndexWitness μ n)

private theorem stepQuantileIndex_spec (μ : PMF ℕ) (n : ℕ) :
    (n : ℝ) * stepTail μ (stepQuantileIndex μ n) ≤ 1 := by
  rw [stepQuantileIndex]
  exact Nat.find_spec (stepQuantileIndexWitness μ n)

private theorem stepQuantileIndex_min (μ : PMF ℕ) {n k : ℕ}
    (hk : k < stepQuantileIndex μ n) : 1 < (n : ℝ) * stepTail μ k := by
  rw [stepQuantileIndex] at hk
  exact lt_of_not_ge (Nat.find_min (stepQuantileIndexWitness μ n) hk)

private theorem stepQuantileIndex_tendsto_atTop (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Tendsto (fun n => stepQuantileIndex μ n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  have hlarge : Tendsto (fun n : ℕ => (n : ℝ) * stepTail μ N) atTop atTop := by
    simpa only [mul_comm] using
      Tendsto.const_mul_atTop (hμ.stepTail_pos N) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) * stepTail μ N :=
    hlarge.eventually_ge_atTop 2
  obtain ⟨B, hB⟩ := eventually_atTop.1 hl
  refine ⟨B, fun n hBn => ?_⟩
  have hn := hB n hBn
  by_contra hnot
  have hle : stepQuantileIndex μ n ≤ N := by omega
  have hleReal : (stepQuantileIndex μ n : ℝ) ≤ (N : ℝ) :=
    (Nat.cast_le (α := ℝ)).mpr hle
  have htail := antitone_stepTail μ hleReal
  have hnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hmono := mul_le_mul_of_nonneg_left htail hnonneg
  have hspec := stepQuantileIndex_spec μ n
  linarith

private theorem stepQuantileIndex_pred_ratio (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    Tendsto (fun n => ((stepQuantileIndex μ n : ℝ) - 1) / stepQuantileIndex μ n) atTop (𝓝 1) := by
  have hq := stepQuantileIndex_tendsto_atTop μ hμ
  have hqreal : Tendsto (fun n => (stepQuantileIndex μ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  have hinv : Tendsto (fun n => ((stepQuantileIndex μ n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hqreal
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [hqreal.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

/-- Existence of an increment quantile for every local Cauchy offspring law. -/
theorem exists_isStepQuantile (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    ∃ a : ℕ → ℝ, IsStepQuantile μ a := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  let q : ℕ → ℝ := fun n => stepQuantileIndex μ n
  have hq : Tendsto q atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (stepQuantileIndex_tendsto_atTop μ hμ)
  refine ⟨q, ?_⟩
  have hpred : Tendsto (fun n => q n - 1) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop (-1) hq
  have hratio : Tendsto (fun n => stepTail μ (q n - 1) / stepTail μ (q n)) atTop (𝓝 1) := by
    exact stepTail_ratio_of_ratio_one μ hμ L hmeas hpos hL hmass hpred hq
      (stepQuantileIndex_pred_ratio μ hμ)
  have hinv := hratio.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [inv_div, inv_one] at hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv
    (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [(stepQuantileIndex_tendsto_atTop μ hμ).eventually_gt_atTop 0] with n hn
    have hp := stepQuantileIndex_min μ (show stepQuantileIndex μ n - 1 < stepQuantileIndex μ n by omega)
    have hposq : 0 < stepTail μ (q n) := hμ.stepTail_pos _
    have hpospred : 0 < stepTail μ ((stepQuantileIndex μ n : ℝ) - 1) := hμ.stepTail_pos _
    have hcast : ((stepQuantileIndex μ n - 1 : ℕ) : ℝ) =
        (stepQuantileIndex μ n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [← hcast]
    have hmul : stepTail μ (q n) ≤
        stepTail μ ((stepQuantileIndex μ n - 1 : ℕ) : ℝ) *
          ((n : ℝ) * stepTail μ (q n)) := by
      have ht := mul_lt_mul_of_pos_left hp hposq
      dsimp [q]
      convert ht.le using 1 <;> ring
    calc
      stepTail μ (q n) / stepTail μ ((stepQuantileIndex μ n - 1 : ℕ) : ℝ) ≤
          (n : ℝ) * stepTail μ (q n) := (div_le_iff₀ (by simpa [hcast] using hpospred)).2 (by
            rw [mul_comm]
            exact hmul)
      _ ≤ (n : ℝ) * stepTail μ (q n) := le_rfl
  · exact Filter.Eventually.of_forall (stepQuantileIndex_spec μ)


end CriticalTrees.Cauchy
