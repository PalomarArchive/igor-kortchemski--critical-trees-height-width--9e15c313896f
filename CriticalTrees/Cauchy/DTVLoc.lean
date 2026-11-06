module

public import CriticalTrees.Cauchy.DTVLocDensity
public import CriticalTrees.Cauchy.ExplorationLaw
public import CriticalTrees.Cauchy.LocalCauchy
import Mathlib.Tactic

/-! # Conditional proof of `thm:dTVLoc` from the local bridge estimate -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace CriticalTrees.Cauchy

private theorem dTVLoc_abs_mul_sub_one_le_three {u v r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : |u - 1| ≤ r) (hv : |v - 1| ≤ r) : |u * v - 1| ≤ 3 * r := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  rw [abs_le]
  constructor <;> nlinarith

private theorem dTVLoc_walkSum_full_eq_stepWord_sum {m : ℕ} (y : Fin m → ℕ) :
    walkSum y m = (stepWord y).sum := by
  simp [walkSum, stepWord, List.sum_ofFn]

/-- The local bridge estimate implies convergence in total variation for both exploration
orders.  This is the provider for `key_thm_dTVLoc`. -/
theorem dTVLoc_of_local (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ} (ha : IsStepQuantile μ a)
    (hloc : Tendsto (fun n : ℕ =>
      ((Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal /
        ((n : ℝ) * (μ (⌈centering μ a n⌉₊ + 1)).toReal)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε) ∧
    (∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.bfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε) := by
  classical
  let δ : ℝ := min (ε / 16) (1 / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδε : δ ≤ ε / 16 := min_le_left _ _
  obtain ⟨η, hη, hη14, hlocal⟩ :=
    eventually_localMass_ratio_on_centering_band μ hμ ha hδ
  have hb : Tendsto (centering μ a) atTop atTop :=
    centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hc : Tendsto (fun n => (⌈centering μ a n⌉₊ + 1 : ℕ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) (tendsto_nat_ceil_atTop.comp hb)
    exact Nat.le_add_right _ _
  have hcSupport := hc.eventually hμ.eventually_support
  have hlocInv : Tendsto (fun n : ℕ =>
      (((Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal /
        ((n : ℝ) * (μ (⌈centering μ a n⌉₊ + 1)).toReal))⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hloc.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hH := Metric.tendsto_nhds.mp hlocInv δ hδ
  have hbadT := (terminalWalk_bad_measureReal_tendsto_zero μ hμ ha hη).eventually
    (Iio_mem_nhds hδ)
  have hbadM := (highStep_measureReal_tendsto_zero μ hμ ha hη).eventually
    (Iio_mem_nhds hδ)
  have hadm : ∀ᶠ n : ℕ in atTop, Law.Admissible μ n := by
    rw [← hμ.admissibleAtTop_eq_atTop]
    exact (eventually_principal.mpr (fun n hn => hn)).filter_mono inf_le_right
  have hmain : ∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε := by
    filter_upwards [hlocal, hb.eventually_ge_atTop (max 16 (4 / η)),
      hb.eventually_gt_atTop 0, hcSupport, hH, hbadT, hbadM, hadm,
      eventually_gt_atTop (0 : ℕ)] with n hlocaln hbLarge hbpos hc0 hHn hbadTn hbadMn hPn hn
    let b : ℝ := centering μ a n
    let P := Measure.pi (fun _ : Fin (n - 1) => μ.toMeasure)
    let T : Set (Fin (n - 1) → ℕ) :=
      {y | η * b < |(walkSum y (n - 1) : ℝ) + b|}
    let M : Set (Fin (n - 1) → ℕ) :=
      {y | ∃ i : Fin (n - 1), η * b < (y i : ℝ) - 1}
    let E : Set (Fin (n - 1) → ℕ) :=
      {y | |(walkSum y (n - 1) : ℝ) + b| ≤ η * b ∧ ∀ i, (y i : ℝ) - 1 ≤ η * b}
    have hbpos' : 0 < b := hbpos
    have hb16 : 16 ≤ b := (le_max_left _ _).trans hbLarge
    have hbη : 4 / η ≤ b := (le_max_right _ _).trans hbLarge
    have hηb4 : 4 ≤ η * b := by
      have hm := mul_le_mul_of_nonneg_right hbη hη.le
      have heq : (4 / η) * η = 4 := by field_simp [hη.ne']
      nlinarith
    have hEsubset : Eᶜ ⊆ T ∪ M := by
      intro y hy
      by_cases ht : |(walkSum y (n - 1) : ℝ) + b| ≤ η * b
      · apply Set.mem_union_right
        change ¬(|(walkSum y (n - 1) : ℝ) + b| ≤ η * b ∧ ∀ i, (y i : ℝ) - 1 ≤ η * b) at hy
        push Not at hy
        obtain ⟨i, hi⟩ := hy ht
        exact ⟨i, by linarith⟩
      · exact Set.mem_union_left _ (not_le.mp ht)
    have hstep (y : Fin (n - 1) → ℕ) (hy : y ∈ E) :
        ∃ hkpos : (0 : ℝ) < (deletionStep n y : ℝ) + 1,
          |(((deletionStep n y + 1).toNat : ℕ) : ℝ) / b - 1| ≤ η := by
      change |(walkSum y (n - 1) : ℝ) + b| ≤ η * b ∧ _ at hy
      have hkreal : (deletionStep n y : ℝ) + 1 = -(walkSum y (n - 1) : ℝ) := by
        rw [dTVLoc_walkSum_full_eq_stepWord_sum]
        unfold deletionStep
        push_cast
        ring
      have hlow : (1 - η) * b ≤ deletionStep n y + 1 := by
        have hh := (abs_le.mp hy.1).2
        rw [hkreal]
        nlinarith
      have hkpos : (0 : ℝ) < (deletionStep n y : ℝ) + 1 := by
        exact (mul_pos (by linarith : 0 < 1 - η) hbpos').trans_le hlow
      refine ⟨hkpos, ?_⟩
      have hkposInt : 0 ≤ deletionStep n y + 1 := by
        exact_mod_cast (show (0 : ℝ) ≤ (deletionStep n y : ℝ) + 1 from hkpos.le)
      have hkcast : (((deletionStep n y + 1).toNat : ℕ) : ℝ) = deletionStep n y + 1 := by
        have hz : (((deletionStep n y + 1).toNat : ℕ) : ℤ) = deletionStep n y + 1 :=
          Int.toNat_of_nonneg hkposInt
        exact_mod_cast hz
      rw [hkcast, hkreal]
      have hident : -(walkSum y (n - 1) : ℝ) / b - 1 =
          -((walkSum y (n - 1) : ℝ) + b) / b := by
        field_simp [hbpos.ne']
        ring
      rw [hident, abs_div, abs_neg, abs_of_pos hbpos']
      exact (div_le_iff₀ hbpos').2 hy.1
    have hunique (y : Fin (n - 1) → ℕ) (hy : y ∈ E) :
        (∀ i, (y i : ℤ) - 1 < deletionStep n y) ∧ -1 ≤ deletionStep n y := by
      change |(walkSum y (n - 1) : ℝ) + b| ≤ η * b ∧ _ at hy
      obtain ⟨hkpos, -⟩ := hstep y hy
      have hkreal : (deletionStep n y : ℝ) + 1 = -(walkSum y (n - 1) : ℝ) := by
        rw [dTVLoc_walkSum_full_eq_stepWord_sum]
        unfold deletionStep
        push_cast
        ring
      have hlow : (1 - η) * b ≤ deletionStep n y + 1 := by
        have hh := (abs_le.mp hy.1).2
        rw [hkreal]
        nlinarith
      have hbig : η * b + 1 < deletionStep n y + 1 := by
        have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * η := by linarith
        have hprod : b / 2 ≤ (1 - 2 * η) * b := by
          nlinarith [mul_le_mul_of_nonneg_right hhalf hbpos.le]
        nlinarith
      constructor
      · intro i
        have hi := hy.2 i
        have hreal : (y i : ℝ) - 1 < deletionStep n y := by linarith
        exact_mod_cast hreal
      · have hint : 0 < deletionStep n y + 1 := by exact_mod_cast hkpos
        omega
    have hratio (y : Fin (n - 1) → ℕ) (hy : y ∈ E) :
        |(μ (deletionStep n y + 1).toNat).toReal /
          (μ (⌈b⌉₊ + 1)).toReal - 1| < δ := by
      obtain ⟨-, hkb⟩ := hstep y hy
      exact hlocaln _ hkb
    have hμc0 : (μ (⌈b⌉₊ + 1)).toReal ≠ 0 := by
      exact ENNReal.toReal_pos hc0 (μ.apply_ne_top _) |>.ne'
    have hPnPos : 0 < Law.sizeMass μ n := hPn
    have hPReal : 0 < (Measure.pi (fun _ : Fin n => μ.toMeasure)
        (countBridges n)).toReal := by
      rw [Universal.bridge_toReal_eq_nat_mul_sizeMass]
      exact mul_pos (by exact_mod_cast hn) (ENNReal.toReal_pos hPnPos.ne' (Law.sizeMass_ne_top μ n))
    have hHabs : |(((Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal /
        ((n : ℝ) * (μ (⌈b⌉₊ + 1)).toReal))⁻¹ - 1| ≤ δ := by
      have hh := hHn
      rw [Real.dist_eq] at hh
      exact hh.le
    have hdensity (y : Fin (n - 1) → ℕ) (hy : y ∈ E) :
        |deletionDensity μ n y - 1| ≤ 3 * δ := by
      have hg : deletionDensity μ n y =
          (((Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal /
            ((n : ℝ) * (μ (⌈b⌉₊ + 1)).toReal))⁻¹ *
            ((μ (deletionStep n y + 1).toNat).toReal / (μ (⌈b⌉₊ + 1)).toReal) := by
        rw [deletionDensity]
        rw [ite_eq_left (hunique y hy)]
        field_simp [hμc0, hPReal.ne']
      rw [hg]
      exact dTVLoc_abs_mul_sub_one_le_three hδ.le hδ1 hHabs (hratio y hy).le
    let f : (Fin (n - 1) → ℕ) → ℝ := fun y => max (1 - deletionDensity μ n y) 0
    have hf0 (y) : 0 ≤ f y := le_max_right _ _
    have hf1 (y) : f y ≤ 1 := by
      apply max_le _ zero_le_one
      have hg : 0 ≤ deletionDensity μ n y := by
        unfold deletionDensity
        split_ifs <;> positivity
      linarith
    have hfInt : Integrable f P := by
      apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      filter_upwards [] with y
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
      exact hf1 y
    have hfGood (y : Fin (n - 1) → ℕ) (hy : y ∈ E) : f y ≤ 3 * δ := by
      have hg := hdensity y hy
      have h1g : 1 - deletionDensity μ n y ≤ |deletionDensity μ n y - 1| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      exact max_le (h1g.trans hg) (by positivity)
    have hpoint (y : Fin (n - 1) → ℕ) :
        f y ≤ Eᶜ.indicator (fun _ => (1 : ℝ)) y + 3 * δ := by
      by_cases hy : y ∈ E
      · rw [Set.indicator_of_notMem (by simpa using hy)]
        simpa using hfGood y hy
      · rw [Set.indicator_of_mem (by simpa using hy)]
        have h1 := hf1 y
        linarith
    have hInd : Integrable (Eᶜ.indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const 1).indicator (Set.to_countable _).measurableSet
    have hfBound : Integrable (fun y => Eᶜ.indicator (fun _ => (1 : ℝ)) y + 3 * δ) P :=
      hInd.add (integrable_const _)
    have hInt : (∫ y, f y ∂P) ≤ P.real Eᶜ + 3 * δ := by
      calc
        _ ≤ ∫ y, Eᶜ.indicator (fun _ => (1 : ℝ)) y + 3 * δ ∂P :=
          integral_mono_ae hfInt hfBound (ae_of_all _ hpoint)
        _ = P.real Eᶜ + 3 * δ := by
          have hEmeas : MeasurableSet Eᶜ := (Set.to_countable _).measurableSet
          rw [integral_add hInd (integrable_const _), integral_indicator_const _ hEmeas,
            integral_const]
          simp [Measure.real, smul_eq_mul]
    have hbad : P.real Eᶜ ≤ 2 * δ := by
      exact ((measureReal_mono hEsubset).trans (measureReal_union_le T M)).trans (by linarith)
    intro A
    calc
      _ ≤ ∫ y, f y ∂P := sizeLaw_dfsPath_artificial_tv_le μ hμ n (by omega) hPnPos A
      _ ≤ P.real Eᶜ + 3 * δ := hInt
      _ ≤ 5 * δ := by linarith
      _ ≤ ε := by linarith
  refine ⟨hmain, hmain.mono ?_⟩
  intro n hn A
  rw [← sizeLaw_dfsPath_eq_bfsPath_of_localCauchy μ hμ n A]
  exact hn A

end CriticalTrees.Cauchy
