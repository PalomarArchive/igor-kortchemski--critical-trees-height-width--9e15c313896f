module

public import CriticalTrees.Cauchy.WalkConcentration
import Mathlib.Tactic

/-! # Uniform concentration at comparable block lengths -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Quantile comparison uniform over every `m ≥ n/3`, with no monotonicity
assumption on the chosen quantile sequence. -/
theorem IsStepQuantile.eventually_le_eight_mul (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ 3 * m → a n ≤ 8 * a m := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  have hat := ha.tendsto_atTop hμ
  have hcut : Tendsto (fun n => a n / 8) atTop atTop := hat.atTop_div_const (by norm_num)
  have ht := (stepTail_mul_div_tendsto_one μ L hmeas hpos hL hmass).comp hcut
  have hLs : Tendsto (fun n => L (a n / 8) / L (a n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using
      (hL (1 / 8) (by norm_num)).comp hat
  have hq := ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass
  have hs : Tendsto (fun n : ℕ => (n : ℝ) * stepTail μ (a n / 8)) atTop (𝓝 8) := by
    have h := ((ht.mul hLs).mul hq).const_mul 8
    norm_num only [one_mul, mul_one] at h
    apply h.congr'
    filter_upwards [hat.eventually_gt_atTop 0, hat.eventually hpos, hcut.eventually hpos]
      with n han hLn hLcn
    change 8 * ((a n / 8 * stepTail μ (a n / 8) / L (a n / 8) *
      (L (a n / 8) / L (a n))) * ((n : ℝ) * L (a n) / a n)) = _
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ha.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [hs.eventually (lt_mem_nhds (by norm_num : (7 : ℝ) < 8)),
    eventually_ge_atTop (3 * N)] with n hn hnN
  intro m hnm
  have hmN : N ≤ m := by omega
  have hqm := hN m hmN
  by_contra hbad
  have hcutle : a m ≤ a n / 8 := by linarith
  have htail := antitone_stepTail μ hcutle
  have hmul := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hnmR : (n : ℝ) ≤ 3 * m := by exact_mod_cast hnm
  have hcomp := mul_le_mul_of_nonneg_right hnmR (hμ.stepTail_pos (a n / 8)).le
  nlinarith

/-- Lattice concentration is uniform for all blocks of at least a third of
the reference sample size. -/
theorem walk_concentration_comparable (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ 3 * m → ∀ k : ℤ,
      ((Measure.pi fun _ : Fin m => μ.toMeasure)
        {ω | ∑ i, ((ω i : ℤ) - 1) = k}).toReal ≤ C / a n := by
  obtain ⟨C, hC, hc⟩ := walk_concentration μ hμ ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.and ((ha.tendsto_atTop hμ).eventually_gt_atTop 0))
  refine ⟨8 * C, by positivity, ?_⟩
  filter_upwards [ha.eventually_le_eight_mul μ hμ, (ha.tendsto_atTop hμ).eventually_gt_atTop 0,
    eventually_ge_atTop (3 * N)] with n hn han hnN
  intro m hnm k
  obtain ⟨hconc, ham⟩ := hN m (by omega)
  apply (hconc k).trans
  apply (div_le_div_iff₀ ham han).mpr
  have hscale := mul_le_mul_of_nonneg_left (hn m hnm) hC.le
  nlinarith

end CriticalTrees.Cauchy
