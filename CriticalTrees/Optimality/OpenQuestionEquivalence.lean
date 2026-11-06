module

public import CriticalTrees.Optimality.Main
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic

/-! # The equivalence embedded in open question 1

The open question itself is not asserted here.  The two displayed probability
properties are the limit and little-`o`/little-`omega` formulations discussed in
the question; only their elementary reparametrization equivalence is proved.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Optimality

/-- The limit formulation in open question 1, along admissible tree sizes. -/
def CriticalShortWideLimits : Prop :=
  ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧
      Tendsto (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) < f n * Real.log (n : ℝ)}).toReal)
        (Law.admissibleAtTop μ) (𝓝 1) ∧
      Tendsto (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (n : ℝ) / f n < (t.width : ℝ)}).toReal)
        (Law.admissibleAtTop μ) (𝓝 1)

/-- The `o_P`/`ω_P` formulation in open question 1, along admissible sizes. -/
def CriticalShortWideProbabilityOrders : Prop :=
  ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree |
          ε * (f n * Real.log (n : ℝ)) ≤ (t.height : ℝ)}).toReal)
        (Law.admissibleAtTop μ) (𝓝 0)) ∧
      (∀ M : ℝ, Tendsto (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree |
          (t.width : ℝ) ≤ M * ((n : ℝ) / f n)}).toReal)
        (Law.admissibleAtTop μ) (𝓝 0))

private theorem eventually_admissible (μ : PMF ℕ) :
    ∀ᶠ n in Law.admissibleAtTop μ, Law.Admissible μ n := by
  rw [Law.admissibleAtTop, eventually_inf_principal]
  exact Eventually.of_forall fun _ hn => hn

private theorem tendsto_compl_one {μ : PMF ℕ} {A : ℕ → Set PlaneTree}
    (hA : Tendsto (fun n => (Law.sizeLaw μ n (A n)).toReal)
      (Law.admissibleAtTop μ) (𝓝 0)) :
    Tendsto (fun n => (Law.sizeLaw μ n (A n)ᶜ).toReal)
      (Law.admissibleAtTop μ) (𝓝 1) := by
  have h : Tendsto (fun n => (1 : ℝ) - (Law.sizeLaw μ n (A n)).toReal)
      (Law.admissibleAtTop μ) (𝓝 (1 - 0)) := tendsto_const_nhds.sub hA
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_admissible μ] with n hn
  let : IsProbabilityMeasure (Law.sizeLaw μ n) := Law.isProbabilityMeasure_sizeLaw μ hn
  exact (probReal_compl_eq_one_sub (μ := Law.sizeLaw μ n)
    (A n).to_countable.measurableSet).symm

private theorem tendsto_compl_zero {μ : PMF ℕ} {A : ℕ → Set PlaneTree}
    (hA : Tendsto (fun n => (Law.sizeLaw μ n (A n)).toReal)
      (Law.admissibleAtTop μ) (𝓝 1)) :
    Tendsto (fun n => (Law.sizeLaw μ n (A n)ᶜ).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  have h := hA.const_sub (1 : ℝ)
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_admissible μ] with n hn
  let : IsProbabilityMeasure (Law.sizeLaw μ n) := Law.isProbabilityMeasure_sizeLaw μ hn
  exact (probReal_compl_eq_one_sub (μ := Law.sizeLaw μ n)
    (A n).to_countable.measurableSet).symm

private theorem tendsto_zero_of_eventual_subset {μ : PMF ℕ} {A B : ℕ → Set PlaneTree}
    (hsub : ∀ᶠ n in Law.admissibleAtTop μ, A n ⊆ B n)
    (hB : Tendsto (fun n => (Law.sizeLaw μ n (B n)).toReal)
      (Law.admissibleAtTop μ) (𝓝 0)) :
    Tendsto (fun n => (Law.sizeLaw μ n (A n)).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hB
  filter_upwards [hsub] with n hn
  exact ENNReal.toReal_mono (Law.sizeLaw_apply_ne_top μ n _) (measure_mono hn)

private theorem eventually_sqrt_mul_log_le {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (f n) * Real.log (n : ℝ) ≤ ε * (f n * Real.log (n : ℝ)) := by
  filter_upwards [hf.eventually_gt_atTop ((1 / ε) ^ 2), hf.eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hfn hfpos hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hs : 1 / ε ≤ Real.sqrt (f n) := by
    rw [show 1 / ε = Real.sqrt ((1 / ε) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hfn.le
  have hOne : 1 ≤ Real.sqrt (f n) * ε := (div_le_iff₀ hε).mp hs
  have hsquare : Real.sqrt (f n) * Real.sqrt (f n) = f n := by
    nlinarith [Real.sq_sqrt hfpos.le]
  have hmul : Real.sqrt (f n) ≤ ε * f n := by
    calc
      Real.sqrt (f n) = 1 * Real.sqrt (f n) := by ring
      _ ≤ (Real.sqrt (f n) * ε) * Real.sqrt (f n) :=
        mul_le_mul_of_nonneg_right hOne (Real.sqrt_nonneg _)
      _ = ε * (Real.sqrt (f n) * Real.sqrt (f n)) := by ring
      _ = ε * f n := by rw [hsquare]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmul hlog

private theorem eventually_mul_div_le_div_sqrt {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * ((n : ℝ) / f n) ≤ (n : ℝ) / Real.sqrt (f n) := by
  have hsqrtTop : Tendsto (fun n => Real.sqrt (f n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  filter_upwards [hsqrtTop.eventually_gt_atTop (max M 0), hf.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hM hfpos hn
  have hsqrt : 0 < Real.sqrt (f n) := Real.sqrt_pos.mpr hfpos
  have hMs : M ≤ Real.sqrt (f n) := (le_max_left _ _).trans hM.le
  have hMn : M * (n : ℝ) ≤ Real.sqrt (f n) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hMs (Nat.cast_nonneg _)
  have hsquare : Real.sqrt (f n) * Real.sqrt (f n) = f n := by
    nlinarith [Real.sq_sqrt hfpos.le]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hfpos hsqrt).mpr
  calc
    M * (n : ℝ) * Real.sqrt (f n) ≤
        (Real.sqrt (f n) * (n : ℝ)) * Real.sqrt (f n) :=
      mul_le_mul_of_nonneg_right hMn (Real.sqrt_nonneg _)
    _ = (n : ℝ) * (Real.sqrt (f n) * Real.sqrt (f n)) := by ring
    _ = (n : ℝ) * f n := by rw [hsquare]

private theorem probability_orders_of_limits
    (hL : CriticalShortWideLimits) : CriticalShortWideProbabilityOrders := by
  intro f hf
  have hsqrt : Tendsto (fun n => Real.sqrt (f n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  obtain ⟨μ, hcritical, hH, hW⟩ := hL (fun n => Real.sqrt (f n)) hsqrt
  have hHcompl : Tendsto (fun n => (Law.sizeLaw μ n
      {t : PlaneTree | (t.height : ℝ) < Real.sqrt (f n) * Real.log (n : ℝ)}ᶜ).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
    have hcompl := tendsto_compl_zero (μ := μ)
      (A := fun n => {t : PlaneTree |
        (t.height : ℝ) < Real.sqrt (f n) * Real.log (n : ℝ)}) hH
    simpa only [Set.compl_ofPred, not_lt] using hcompl
  have hWcompl : Tendsto (fun n => (Law.sizeLaw μ n
      {t : PlaneTree | (n : ℝ) / Real.sqrt (f n) < (t.width : ℝ)}ᶜ).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
    have hcompl := tendsto_compl_zero (μ := μ)
      (A := fun n => {t : PlaneTree |
        (n : ℝ) / Real.sqrt (f n) < (t.width : ℝ)}) hW
    simpa only [Set.compl_ofPred, not_lt] using hcompl
  refine ⟨μ, hcritical, ?_, ?_⟩
  · intro ε hε
    apply tendsto_zero_of_eventual_subset
      (B := fun n => {t : PlaneTree |
        (t.height : ℝ) < Real.sqrt (f n) * Real.log (n : ℝ)}ᶜ) _ hHcompl
    have he := eventually_sqrt_mul_log_le hf hε
    rw [Law.admissibleAtTop, eventually_inf_principal]
    filter_upwards [he] with n hn hadm
    intro t ht
    change ¬(t.height : ℝ) < Real.sqrt (f n) * Real.log (n : ℝ)
    change ε * (f n * Real.log (n : ℝ)) ≤ (t.height : ℝ) at ht
    exact not_lt.mpr (hn.trans ht)
  · intro M
    apply tendsto_zero_of_eventual_subset
      (B := fun n => {t : PlaneTree |
        (n : ℝ) / Real.sqrt (f n) < (t.width : ℝ)}ᶜ) _ hWcompl
    have he := eventually_mul_div_le_div_sqrt hf M
    rw [Law.admissibleAtTop, eventually_inf_principal]
    filter_upwards [he] with n hn hadm
    intro t ht
    change ¬(n : ℝ) / Real.sqrt (f n) < (t.width : ℝ)
    change (t.width : ℝ) ≤ M * ((n : ℝ) / f n) at ht
    exact not_lt.mpr (ht.trans hn)

private theorem limits_of_probability_orders
    (hO : CriticalShortWideProbabilityOrders) : CriticalShortWideLimits := by
  intro f hf
  obtain ⟨μ, hcritical, hH, hW⟩ := hO f hf
  refine ⟨μ, hcritical, ?_, ?_⟩
  · have hH1 := hH 1 zero_lt_one
    have hcompl := tendsto_compl_one (μ := μ)
      (A := fun n => {t : PlaneTree |
        1 * (f n * Real.log (n : ℝ)) ≤ (t.height : ℝ)}) hH1
    simpa only [Set.compl_ofPred, not_le, one_mul] using hcompl
  · have hW1 := hW 1
    have hcompl := tendsto_compl_one (μ := μ)
      (A := fun n => {t : PlaneTree |
        (t.width : ℝ) ≤ 1 * ((n : ℝ) / f n)}) hW1
    simpa only [Set.compl_ofPred, not_le, one_mul] using hcompl

/-- The two assertions embedded in open question 1 are equivalent. -/
theorem criticalShortWideLimits_iff_probability_orders :
    CriticalShortWideLimits ↔ CriticalShortWideProbabilityOrders :=
  ⟨probability_orders_of_limits, limits_of_probability_orders⟩

end CriticalTrees.Optimality
