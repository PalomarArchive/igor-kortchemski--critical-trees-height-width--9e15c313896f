module

public import CriticalTrees.Cauchy.DeletionDensityAux
public import CriticalTrees.Cauchy.LocalCauchyDefinitions
public import CriticalTrees.Universal.TreeSize
public import CriticalTrees.Law.Exploration

/-!
# Total-variation bound for the artificial excursion (blueprint Lemmas 6–8)

For `y : Fin (n - 1) → ℕ` the appended step is `k(y) = -1 - ∑ (y i - 1)`, and the deletion density
is `g_n(y) = n μ(k(y) + 1) / P_n` on `{k(y) > max (y i - 1), k(y) ≥ -1}` and `0` elsewhere,
where `P_n = P(S_n = -1)` (blueprint (14)). The size-conditioned DFS exploration path and the
artificial excursion path are within total variation `∫ (1 - g_n)₊` (blueprint (15)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

/-- The appended step `k(y) = -1 - ∑ (y i - 1)`. -/
def deletionStep (n : ℕ) (y : Fin (n - 1) → ℕ) : ℤ := -1 - (stepWord y).sum

/-- The deletion density `g_n` of blueprint (14), with `P_n = P(S_n = -1)`. -/
noncomputable def deletionDensity (μ : PMF ℕ) (n : ℕ) (y : Fin (n - 1) → ℕ) : ℝ :=
  if (∀ i, (y i : ℤ) - 1 < deletionStep n y) ∧ -1 ≤ deletionStep n y then
    (n : ℝ) * (μ (deletionStep n y + 1).toNat).toReal /
      (Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal
  else 0

theorem sum_stepWord_aux {m : ℕ} (y : Fin m → ℕ) :
    (stepWord y).sum = ((∑ i, y i : ℕ) : ℤ) - m := by
  simp [stepWord, List.sum_ofFn, Finset.sum_sub_distrib]

theorem deletionCond_iff {m : ℕ} (y : Fin m → ℕ) :
    ((∀ i, (y i : ℤ) - 1 < deletionStep (m + 1) y) ∧ -1 ≤ deletionStep (m + 1) y) ↔
      IsGoodDeletion y := by
  have hk : deletionStep (m + 1) y = (m : ℤ) - ∑ i, (y i : ℤ) - 1 := by
    show -1 - (stepWord y).sum = _
    rw [sum_stepWord_aux]
    push_cast
    ring
  unfold IsGoodDeletion delCount
  rw [hk]
  have hs : ∑ i, ((y i : ℕ) : ℤ) = ((∑ i, y i : ℕ) : ℤ) := by push_cast; rfl
  rw [hs]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∑ i, y i ≤ m := by omega
    exact ⟨h3, fun i => by have := h1 i; omega⟩
  · rintro ⟨h3, h1⟩
    exact ⟨fun i => by have := h1 i; omega, by omega⟩

theorem deletionDensity_eq_of_good (μ : PMF ℕ) {m : ℕ} (y : Fin m → ℕ) (hy : IsGoodDeletion y) :
    deletionDensity μ (m + 1) y = ((m + 1 : ℕ) : ℝ) * (μ (delCount y)).toReal /
      (Measure.pi (fun _ : Fin (m + 1) => μ.toMeasure) (countBridges (m + 1))).toReal := by
  have hk : (deletionStep (m + 1) y + 1).toNat = delCount y := by
    show (-1 - (stepWord y).sum + 1).toNat = _
    unfold delCount
    rw [sum_stepWord_aux]
    have := hy.1
    omega
  simp only [deletionDensity]
  split_ifs with h
  · rw [hk]
  · exact absurd ((deletionCond_iff y).mpr hy) h

theorem deletionDensity_eq_zero (μ : PMF ℕ) {m : ℕ} (y : Fin m → ℕ) (hy : ¬ IsGoodDeletion y) :
    deletionDensity μ (m + 1) y = 0 := by
  simp only [deletionDensity]
  split_ifs with h
  · exact absurd ((deletionCond_iff y).mp h) hy
  · rfl

theorem deletionDensity_nonneg (μ : PMF ℕ) {m : ℕ} (y : Fin m → ℕ) :
    0 ≤ deletionDensity μ (m + 1) y := by
  by_cases hy : IsGoodDeletion y
  · rw [deletionDensity_eq_of_good μ y hy]; positivity
  · rw [deletionDensity_eq_zero μ y hy]

/-- Core inequality: the thinned density, weighted by the iid mass, is below the conditioned
size law of the DFS path event. -/
theorem tsum_min_density_le_sizeLaw (μ : PMF ℕ) (m : ℕ) (hP : 0 < Law.sizeMass μ (m + 1))
    (A : Set (List ℤ)) :
    ∑' y : Fin m → ℕ,
        Set.indicator {y | cumulativePath (artificialWord (m + 1) y) ∈ A}
          (fun y => ENNReal.ofReal (min (deletionDensity μ (m + 1) y) 1) *
            ∏ i, μ (y i)) y ≤
      Law.sizeLaw μ (m + 1) {t : PlaneTree | t.dfsPath ∈ A} := by
  classical
  set Pn := Measure.pi (fun _ : Fin (m + 1) => μ.toMeasure) (countBridges (m + 1)) with hPn
  have hPr : Pn.toReal = ((m + 1 : ℕ) : ℝ) * (Law.sizeMass μ (m + 1)).toReal :=
    Universal.bridge_toReal_eq_nat_mul_sizeMass μ (m + 1)
  have hsm : 0 < (Law.sizeMass μ (m + 1)).toReal :=
    ENNReal.toReal_pos hP.ne' (Law.sizeMass_ne_top μ _)
  have hPpos : 0 < Pn.toReal := by rw [hPr]; positivity
  have hPne0 : Pn ≠ 0 := fun h => by simp [h] at hPpos
  have hPnet : Pn ≠ ⊤ := measure_ne_top _ _
  have hmassg : ∀ y : Fin m → ℕ, IsGoodDeletion y →
      Pn * ENNReal.ofReal (deletionDensity μ (m + 1) y) =
        ((m + 1 : ℕ) : ℝ≥0∞) * μ (delCount y) := by
    intro y hy
    rw [deletionDensity_eq_of_good μ y hy, ← ENNReal.ofReal_toReal hPnet,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have : Pn.toReal * (((m + 1 : ℕ) : ℝ) * (μ (delCount y)).toReal / Pn.toReal) =
        ((m + 1 : ℕ) : ℝ) * (μ (delCount y)).toReal := by field_simp
    rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hpt : ∀ y : Fin m → ℕ,
      Pn * Set.indicator {y | cumulativePath (artificialWord (m + 1) y) ∈ A}
          (fun y => ENNReal.ofReal (min (deletionDensity μ (m + 1) y) 1) * ∏ i, μ (y i)) y ≤
        Set.indicator {y | IsGoodDeletion y ∧ artificialWord (m + 1) y ∈ cumulativePath ⁻¹' A}
          (fun y => ((m + 1 : ℕ) : ℝ≥0∞) * (μ (delCount y) * ∏ i, μ (y i))) y := by
    intro y
    by_cases hF : y ∈ {y | cumulativePath (artificialWord (m + 1) y) ∈ A}
    · rw [Set.indicator_of_mem hF]
      by_cases hg : IsGoodDeletion y
      · rw [Set.indicator_of_mem (show y ∈ {y | IsGoodDeletion y ∧ artificialWord (m + 1) y ∈
          cumulativePath ⁻¹' A} from ⟨hg, hF⟩)]
        calc Pn * (ENNReal.ofReal (min (deletionDensity μ (m + 1) y) 1) * ∏ i, μ (y i))
            ≤ Pn * (ENNReal.ofReal (deletionDensity μ (m + 1) y) * ∏ i, μ (y i)) := by
              gcongr
              exact min_le_left _ _
          _ = _ := by rw [← mul_assoc, hmassg y hg, mul_assoc]; rfl
      · rw [deletionDensity_eq_zero μ y hg]
        simp
    · rw [Set.indicator_of_notMem hF]
      simp
  rw [Law.sizeLaw_dfsPath_vervaat, cond_apply (Set.to_countable _).measurableSet]
  have hν : (Measure.pi fun _ : Fin (m + 1) => μ.toMeasure)
      (countBridges (m + 1) ∩ vervaatEvent (m + 1) (cumulativePath ⁻¹' A)) =
        ∑' ω : Fin (m + 1) → ℕ, Set.indicator
          (countBridges (m + 1) ∩ vervaatEvent (m + 1) (cumulativePath ⁻¹' A))
          (fun ω => ∏ i, μ (ω i)) ω := by
    rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
    simp only [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [hν]
  calc _ = Pn⁻¹ * (Pn * _) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hPne0 hPnet, one_mul]
    _ ≤ _ := by
      gcongr
      rw [← ENNReal.tsum_mul_left]
      exact (ENNReal.tsum_le_tsum hpt).trans (tsum_good_deletion_le μ m (cumulativePath ⁻¹' A))

theorem pi_singleton_toMeasure (μ : PMF ℕ) {m : ℕ} (y : Fin m → ℕ) :
    (Measure.pi fun _ : Fin m => μ.toMeasure) {y} = ∏ i, μ (y i) := by
  simp only [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem tv_core (μ : PMF ℕ) (m : ℕ) (hP : 0 < Law.sizeMass μ (m + 1)) (A : Set (List ℤ)) :
    |(Law.sizeLaw μ (m + 1) {t : PlaneTree | t.dfsPath ∈ A}).toReal -
        ((Measure.pi fun _ : Fin m => μ.toMeasure)
          {y | cumulativePath (artificialWord (m + 1) y) ∈ A}).toReal| ≤
      ∫ y, max (1 - deletionDensity μ (m + 1) y) 0 ∂(Measure.pi fun _ : Fin m => μ.toMeasure) := by
  classical
  set Q := Measure.pi fun _ : Fin m => μ.toMeasure with hQ
  have : IsProbabilityMeasure (Law.sizeLaw μ (m + 1)) := Law.isProbabilityMeasure_sizeLaw μ hP
  set g : (Fin m → ℕ) → ℝ := fun y => deletionDensity μ (m + 1) y with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => deletionDensity_nonneg μ y
  set h : (Fin m → ℕ) → ℝ≥0∞ := fun y => ENNReal.ofReal (min (g y) 1) with hh
  set u : (Fin m → ℕ) → ℝ≥0∞ := fun y => ENNReal.ofReal (max (1 - g y) 0) with hu
  have hhu : ∀ y, h y + u y = 1 := by
    intro y
    simp only [hh, hu]
    rw [← ENNReal.ofReal_add (le_min (hg0 y) zero_le_one) (le_max_right _ _)]
    have : min (g y) 1 + max (1 - g y) 0 = 1 := by
      rcases le_total (g y) 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_right (by linarith)]; ring
    rw [this, ENNReal.ofReal_one]
  let F : Set (List ℤ) → Set (Fin m → ℕ) := fun A => {y | cumulativePath (artificialWord (m + 1) y) ∈ A}
  let s : Set (List ℤ) → ℝ≥0∞ := fun A => ∑' y, Set.indicator (F A) (fun y => h y * ∏ i, μ (y i)) y
  let d : Set (List ℤ) → ℝ≥0∞ := fun A => ∑' y, Set.indicator (F A) (fun y => u y * ∏ i, μ (y i)) y
  have hsd : ∀ A, Q (F A) = s A + d A := by
    intro A
    rw [← Measure.tsum_indicator_apply_singleton Q _ (Set.to_countable _).measurableSet,
      ← ENNReal.tsum_add]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ F A
    · simp only [Set.indicator_of_mem hy, ← add_mul, hhu, one_mul]
      exact pi_singleton_toMeasure μ y
    · simp only [Set.indicator_of_notMem hy, add_zero]
  have hdd : ∀ A, d A + d Aᶜ = ∑' y, u y * ∏ i, μ (y i) := by
    intro A
    simp only [d]
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun y => ?_
    have hc : F Aᶜ = (F A)ᶜ := by ext y; simp [F]
    rw [hc]
    have := congrFun (Set.indicator_self_add_compl (F A) (fun y => u y * ∏ i, μ (y i))) y
    simpa only [Pi.add_apply] using this
  have hcore : ∀ A, s A ≤ Law.sizeLaw μ (m + 1) {t : PlaneTree | t.dfsPath ∈ A} :=
    fun A => tsum_min_density_le_sizeLaw μ m hP A
  have hint : ∫ y, max (1 - deletionDensity μ (m + 1) y) 0 ∂Q =
      (∑' y, u y * ∏ i, μ (y i)).toReal := by
    refine (integral_eq_lintegral_of_nonneg_ae
      (f := fun y => max (1 - deletionDensity μ (m + 1) y) 0)
      (Filter.Eventually.of_forall fun y => le_max_right _ _)
      (measurable_of_countable _).aestronglyMeasurable).trans ?_
    rw [lintegral_countable']
    congr 1
    refine tsum_congr fun y => ?_
    rw [pi_singleton_toMeasure]
  rw [hint]
  set l := Law.sizeLaw μ (m + 1) {t : PlaneTree | t.dfsPath ∈ A} with hl
  set l' := Law.sizeLaw μ (m + 1) {t : PlaneTree | t.dfsPath ∈ Aᶜ} with hl'
  have hll : l + l' = 1 := by
    have := measure_add_measure_compl (μ := Law.sizeLaw μ (m + 1))
      (Set.to_countable {t : PlaneTree | t.dfsPath ∈ A}).measurableSet
    rw [measure_univ] at this
    have hc : {t : PlaneTree | t.dfsPath ∈ Aᶜ} = {t : PlaneTree | t.dfsPath ∈ A}ᶜ := by
      ext t; simp
    rw [hl', hc]
    exact this
  have hqq : Q (F A) + Q (F Aᶜ) = 1 := by
    have := measure_add_measure_compl (μ := Q) (Set.to_countable (F A)).measurableSet
    rw [measure_univ] at this
    have hc : F Aᶜ = (F A)ᶜ := by ext y; simp [F]
    rw [hc]
    exact this
  have e1 := hsd A
  have e2 := hsd Aᶜ
  have e3 := hdd A
  have c1 := hcore A
  have c2 := hcore Aᶜ
  have t1 : Q (F A) ≠ ⊤ := measure_ne_top _ _
  have t2 : Q (F Aᶜ) ≠ ⊤ := measure_ne_top _ _
  have t3 : l ≠ ⊤ := measure_ne_top _ _
  have t4 : l' ≠ ⊤ := measure_ne_top _ _
  rw [e1] at t1 hqq
  rw [e2] at t2 hqq
  obtain ⟨ts, td⟩ := ENNReal.add_ne_top.mp t1
  obtain ⟨ts', td'⟩ := ENNReal.add_ne_top.mp t2
  have hqq' := congrArg ENNReal.toReal hqq
  have hll' := congrArg ENNReal.toReal hll
  have he3 := congrArg ENNReal.toReal e3
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ts, td⟩) (ENNReal.add_ne_top.mpr ⟨ts', td'⟩),
    ENNReal.toReal_add ts td, ENNReal.toReal_add ts' td'] at hqq'
  rw [ENNReal.toReal_add t3 t4] at hll'
  rw [ENNReal.toReal_add td td'] at he3
  rw [e1]
  have r1 := ENNReal.toReal_mono t3 c1
  have r2 := ENNReal.toReal_mono t4 c2
  have := ENNReal.toReal_nonneg (a := d A)
  have := ENNReal.toReal_nonneg (a := d Aᶜ)
  rw [ENNReal.toReal_add ts td, abs_le]
  constructor <;> simp only [ENNReal.toReal_one] at hqq' hll' <;> linarith

/-- Blueprint (15): the size-conditioned DFS exploration path and the artificial excursion are
within total variation `∫ (1 - g_n)₊`. -/
theorem sizeLaw_dfsPath_artificial_tv_le (μ : PMF ℕ) (_hμ : IsLocalCauchy μ) (n : ℕ)
    (hn : 1 ≤ n) (hP : 0 < Law.sizeMass μ n) (A : Set (List ℤ)) :
    |(Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal - artificialProb μ n A| ≤
      ∫ y, max (1 - deletionDensity μ n y) 0 ∂(Measure.pi fun _ : Fin (n - 1) => μ.toMeasure) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact tv_core μ m hP A

end CriticalTrees.Cauchy
