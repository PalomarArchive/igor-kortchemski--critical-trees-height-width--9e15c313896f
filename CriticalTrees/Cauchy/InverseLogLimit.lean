module

public import CriticalTrees.Cauchy.InverseIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Ring

/-! # The inverse survival scale has a sublinear logarithm

The actual residual composed with the inverse is nonnegative, decreases and
tends to zero. Its integral average is bounded by its discrete Cesàro average.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Residual monotonicity and inverse antitonicity give this actual composition
its required monotonicity, without an asymptotic assumption. -/
private theorem antitoneOn_residual_inverse (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    AntitoneOn (fun x => ell μ (inverseSurvivalScale μ x)) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact monotoneOn_ell μ hm
    ⟨(inverseSurvivalScale_mem μ y).1.le, (inverseSurvivalScale_mem μ y).2⟩
    ⟨(inverseSurvivalScale_mem μ x).1.le, (inverseSurvivalScale_mem μ x).2⟩
    ((strictAntiOn_inverseSurvivalScale μ hm hne).antitoneOn hx hy hxy)

/-- Endpoint continuity applies to the actual inverse values approaching zero. -/
theorem ell_inverse_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (fun x => ell μ (inverseSurvivalScale μ x)) atTop (𝓝 0) := by
  have hinv : Tendsto (inverseSurvivalScale μ) atTop (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨inverseSurvivalScale_tendsto_zero μ hm hne,
      Eventually.of_forall fun x =>
        ⟨(inverseSurvivalScale_mem μ x).1.le, (inverseSurvivalScale_mem μ x).2⟩⟩
  have hcont := continuousOn_ell μ hm 0 (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  simpa only [ell_zero, Function.comp_def] using hcont.tendsto.comp hinv

/-- The source logarithmic inverse estimate, in the stronger general critical
non-unary setting and with no local-Cauchy regularity hypothesis. -/
theorem inverse_log_div_tendsto_zero (μ : PMF ℕ)
    (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (fun n : ℕ => Real.log (inverseSurvivalScale μ (n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
  let H : ℝ → ℝ := fun x => ell μ (inverseSurvivalScale μ x)
  have hseq : Tendsto (fun n : ℕ => H (n : ℝ)) atTop (𝓝 0) :=
    (ell_inverse_tendsto_zero μ hm hne).comp tendsto_natCast_atTop_atTop
  have hcesaro := hseq.cesaro
  have hnonneg (x : ℝ) : 0 ≤ H x :=
    ell_nonneg μ hm (inverseSurvivalScale_mem μ x).1.le (inverseSurvivalScale_mem μ x).2
  have hint_nonneg (n : ℕ) : 0 ≤ ∫ x in (0 : ℝ)..(n : ℝ), H x :=
    intervalIntegral.integral_nonneg (Nat.cast_nonneg n) fun x _ => hnonneg x
  have hint_le (n : ℕ) : (∫ x in (0 : ℝ)..(n : ℝ), H x) ≤
      ∑ i ∈ Finset.range n, H (i : ℝ) := by
    have hanti : AntitoneOn H (Set.Icc (0 : ℝ) (0 + (n : ℝ))) :=
      (antitoneOn_residual_inverse μ hm hne).mono fun x hx => hx.1
    simpa only [zero_add] using hanti.integral_le_sum
  have haverage : Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * (∫ x in (0 : ℝ)..(n : ℝ), H x)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hint_nonneg n))
      (fun n => mul_le_mul_of_nonneg_left (hint_le n) (inv_nonneg.mpr (Nat.cast_nonneg n)))
      hcesaro
  have hneg := haverage.neg
  rw [neg_zero] at hneg
  convert hneg using 1
  funext n
  change Real.log (inverseSurvivalScale μ (n : ℝ)) / (n : ℝ) =
    -((n : ℝ)⁻¹ * (∫ x in (0 : ℝ)..(n : ℝ), ell μ (inverseSurvivalScale μ x)))
  rw [integral_ell_inverse μ hm hne (Nat.cast_nonneg n)]
  ring

end CriticalTrees.Cauchy
