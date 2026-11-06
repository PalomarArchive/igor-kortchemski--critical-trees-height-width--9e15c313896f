module

public import CriticalTrees.Optimality.PrintedRouteHubTrees
public import CriticalTrees.Optimality.HeightMixture
public import CriticalTrees.Optimality.LargeDegree
public import CriticalTrees.Law.SubsequenceLimsup
public import CriticalTrees.Tree.Geometry
public import CriticalTrees.Law.CompressionCoupling
public import CriticalTrees.Optimality.PrintedRouteAssemblyParameters
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic

/-! # Assembly of the printed optimality proof (source 1293–1305)

The hub ceiling bound works for every positive maximum degree, including when
its threshold exceeds the tree size. Consequently the source's preliminary
`f = o(n)` reduction is unnecessary. We apply large-degree existence directly
to `sqrt f`; eventual estimates below use only divergence, never monotonicity.
Width is bounded below by the maximum degree of the original tree (correcting
the comparison-tree notation in the source's final sentence).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace CriticalTrees.Optimality

theorem isHubDegreeVector_of_terminal {n : ℕ} (e : Fin n → ℕ) (a : Fin n)
    (hsum : ∑ i, e i = n - 1) (he : ∀ i, i ≠ a → e i ≤ 1) :
    IsHubDegreeVector e a (e a) := by
  classical
  have hoff := sum_eq_card_filter_eq_one_of_le_one (s := Finset.univ.erase a) e
    (fun i hi => he i (Finset.ne_of_mem_erase hi))
  have hsplit := Finset.sum_erase_add (Finset.univ) e (Finset.mem_univ a)
  rw [hsum] at hsplit
  have hcount := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase a)
    (fun i => e i = 1)
  have hnot : ((Finset.univ.erase a).filter fun i => ¬ e i = 1) =
      ((Finset.univ.erase a).filter fun i => e i = 0) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, h⟩
      have := he i (Finset.ne_of_mem_erase hi)
      exact ⟨hi, by omega⟩
    · rintro ⟨hi, h⟩
      exact ⟨hi, by omega⟩
  rw [hnot] at hcount
  simp only [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin] at hcount
  exact ⟨rfl, he, by omega, by omega⟩

theorem degreeHeightCDF_eq_prob {n : ℕ} (d : Fin n → ℕ) (t : ℝ) :
    degreeHeightCDF d t = ((Measure.uniformOfFinset (Law.degreeFinset d))
      {T : LabeledTree n | (T.height : ℝ) ≤ t}).toReal := by
  classical
  rw [Measure.uniformOfFinset_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, degreeHeightCDF, Set.mem_ofPred_eq]

theorem degree_height_tail_eq_one_sub_CDF {n : ℕ} (d : Fin n → ℕ)
    (hd : FoataFuchs.ValidDegree d) (t : ℝ) :
    ((Measure.uniformOfFinset (Law.degreeFinset d))
      {T : LabeledTree n | t < (T.height : ℝ)}).toReal = 1 - degreeHeightCDF d t := by
  let : IsProbabilityMeasure (Measure.uniformOfFinset (Law.degreeFinset d)) :=
    Probability.isProbabilityMeasure_uniformOfFinset _ (Law.degreeFinset_nonempty_of_valid d hd)
  rw [degreeHeightCDF_eq_prob]
  simpa only [Measure.real, Set.compl_ofPred, not_le] using
    probReal_compl_eq_one_sub (μ := Measure.uniformOfFinset (Law.degreeFinset d))
      (Set.to_countable {T : LabeledTree n | (T.height : ℝ) ≤ t}).measurableSet

/-- The printed skew comparison followed by the actual hub-tree tail bound. -/
theorem printed_fixed_degree_height_tail {n : ℕ} (hn : 2 ≤ n)
    (d : Fin n → ℕ) (hd : FoataFuchs.ValidDegree d) (a : Fin n)
    (hmax : ∀ i, d i ≤ d a) (hΔ : 1 ≤ d a) :
    ((Measure.uniformOfFinset (Law.degreeFinset d)) {T : LabeledTree n |
      2 * Nat.ceil (2 * (n : ℝ) * Real.log n / (d a : ℝ)) + 1 < T.height}).toReal ≤
      (d a + 1 : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
  classical
  have hdsum : ∑ i, d i = n - 1 := by have := hd; unfold FoataFuchs.ValidDegree at this; omega
  obtain ⟨e, hesum, hea, he, _⟩ := exists_hub_terminal hn a d hdsum hmax
  have hehub : IsHubDegreeVector e a (d a) := by
    simpa only [hea] using isHubDegreeVector_of_terminal e a hesum he
  have hevalid : FoataFuchs.ValidDegree e := by unfold FoataFuchs.ValidDegree; omega
  let L := 2 * Nat.ceil (2 * (n : ℝ) * Real.log n / (d a : ℝ)) + 1
  have hdom := degreeHeightCDF_hub_le hn d e a hdsum hmax hehub (L : ℝ)
  have htail := hub_height_tail_ceil hehub hΔ
  have htail' : ((Measure.uniformOfFinset (Law.degreeFinset e))
      {T : LabeledTree n | (L : ℝ) < (T.height : ℝ)}).toReal ≤
      (d a + 1 : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
    rw [Measure.uniformOfFinset_apply]
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast, Set.mem_ofPred_eq, Nat.cast_lt, L] using htail
  rw [degree_height_tail_eq_one_sub_CDF e hevalid] at htail'
  have ht : ((Measure.uniformOfFinset (Law.degreeFinset d))
      {T : LabeledTree n | (L : ℝ) < (T.height : ℝ)}).toReal ≤
      (d a + 1 : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
    rw [degree_height_tail_eq_one_sub_CDF d hd]
    linarith
  simpa only [Nat.cast_lt, L] using ht

/-- Mix the printed degree-fibre estimate through genuine degree conditioning. -/
theorem printed_height_tail_le_degree_tail (μ : PMF ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hadm : Law.Admissible μ n) (g : ℝ) (hg : 0 < g) :
    (Law.sizeLaw μ n {t : PlaneTree | 4 * g * Real.log (n : ℝ) + 3 ≤ (t.height : ℝ)}).toReal ≤
      (Law.sizeLaw μ n {t : PlaneTree | (t.maxDegree : ℝ) ≤ (n : ℝ) / g}).toReal +
        1 / (n : ℝ) := by
  classical
  apply tall_height_le_small_degree_add μ n hadm _ _ _ (by positivity)
  intro d hd ⟨b, hb⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨b, Finset.mem_univ b⟩ d
  have hmax : ∀ i, d i ≤ d a := by
    intro i
    rw [← ha]
    exact Finset.le_sup (Finset.mem_univ i)
  have hD : (n : ℝ) / g < (d a : ℝ) :=
    hb.trans_le (by exact_mod_cast hmax b)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hΔpos : 0 < (d a : ℝ) := (div_pos hnpos hg).trans hD
  have hΔ : 1 ≤ d a := by exact_mod_cast (show 0 < d a by exact_mod_cast hΔpos)
  let L := Nat.ceil (2 * (n : ℝ) * Real.log n / (d a : ℝ))
  have hthreshold := printed_heightCeil_threshold n hn g (d a : ℝ) hg hD
  let : IsProbabilityMeasure (Measure.uniformOfFinset (Law.degreeFinset d)) :=
    Probability.isProbabilityMeasure_uniformOfFinset _ (Law.degreeFinset_nonempty_of_valid d hd)
  have hsub : {T : LabeledTree n | 4 * g * Real.log (n : ℝ) + 3 ≤ (T.height : ℝ)} ⊆
      {T : LabeledTree n | 2 * L + 1 < T.height} := by
    intro T hT
    have hreal : 2 * (L : ℝ) + 1 < (T.height : ℝ) := hthreshold.trans_le hT
    exact_mod_cast hreal
  have hsum : (∑ i, d i) + 1 = n := hd
  have hda : d a + 1 ≤ n := by
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ a)
    omega
  have hdaR : (d a : ℝ) + 1 ≤ n := by exact_mod_cast hda
  have herror : (d a + 1 : ℝ) * (n : ℝ) ^ (-2 : ℤ) ≤ 1 / (n : ℝ) := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-2 : ℤ) :=
        mul_le_mul_of_nonneg_right hdaR (by positivity)
      _ = _ := by rw [zpow_neg, zpow_ofNat]; field_simp
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    ((printed_fixed_degree_height_tail hn d hd a hmax hΔ).trans herror)

theorem printed_short_height_ge_large_degree_sub (μ : PMF ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hadm : Law.Admissible μ n) (g H : ℝ) (hg : 0 < g)
    (hH : 4 * g * Real.log (n : ℝ) + 3 ≤ H) :
    (Law.sizeLaw μ n {t : PlaneTree | (n : ℝ) / g < (t.maxDegree : ℝ)}).toReal -
        1 / (n : ℝ) ≤
      (Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) < H}).toReal := by
  let : IsProbabilityMeasure (Law.sizeLaw μ n) := Law.isProbabilityMeasure_sizeLaw μ hadm
  let A : Set PlaneTree := {t | (t.height : ℝ) < H}
  let B : Set PlaneTree := {t | (n : ℝ) / g < (t.maxDegree : ℝ)}
  have hAc := probReal_compl_eq_one_sub (μ := Law.sizeLaw μ n) A.to_countable.measurableSet
  have hBc := probReal_compl_eq_one_sub (μ := Law.sizeLaw μ n) B.to_countable.measurableSet
  change (Law.sizeLaw μ n Aᶜ).toReal = 1 - (Law.sizeLaw μ n A).toReal at hAc
  change (Law.sizeLaw μ n Bᶜ).toReal = 1 - (Law.sizeLaw μ n B).toReal at hBc
  have hsub : Aᶜ ⊆ {t : PlaneTree | 4 * g * Real.log (n : ℝ) + 3 ≤ (t.height : ℝ)} := by
    intro t ht
    change ¬ (t.height : ℝ) < H at ht
    exact hH.trans (le_of_not_gt ht)
  have hbad : {t : PlaneTree | (t.maxDegree : ℝ) ≤ (n : ℝ) / g} = Bᶜ := by
    ext t
    simp [B]
  have hbound := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (printed_height_tail_le_degree_tail μ n hn hadm g hg)
  rw [hbad, hAc, hBc] at hbound
  change (Law.sizeLaw μ n B).toReal - 1 / (n : ℝ) ≤ (Law.sizeLaw μ n A).toReal
  linarith

/-- The printed route gives both probability limits along the same admissible
subsequence, by applying large-degree existence to `sqrt f`. -/
theorem printed_short_wide_subsequence (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧ ∃ m : ℕ → ℕ, StrictMono m ∧
      (∀ i, Law.Admissible μ (m i)) ∧
      Tendsto (fun i => (Law.sizeLaw μ (m i)
        {t : PlaneTree | (t.height : ℝ) < f (m i) * Real.log (m i : ℝ)}).toReal)
        atTop (𝓝 1) ∧
      Tendsto (fun i => (Law.sizeLaw μ (m i)
        {t : PlaneTree | (m i : ℝ) / f (m i) < (t.width : ℝ)}).toReal)
        atTop (𝓝 1) := by
  have hg : Tendsto (fun n => Real.sqrt (f n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  obtain ⟨μ, hcritical, _, _, m, hm, hadm, hdegree⟩ := large_degree_subsequence _ hg
  have hparameters := printed_sqrt_parameters f hf m hm
  have hinv : Tendsto (fun i => 1 / (m i : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hm.tendsto_atTop
  refine ⟨μ, hcritical, m, hm, hadm, ?_, ?_⟩
  · have hlower := hdegree.sub hinv
    simp only [sub_zero] at hlower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    · filter_upwards [hparameters] with i hi
      exact printed_short_height_ge_large_degree_sub μ (m i) hi.1 (hadm i)
        (Real.sqrt (f (m i))) (f (m i) * Real.log (m i : ℝ)) hi.2.1 hi.2.2.1
    · exact Eventually.of_forall fun i => Law.sizeLaw_real_le_one μ (m i) _
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hdegree tendsto_const_nhds
    · filter_upwards [hparameters] with i hi
      apply ENNReal.toReal_mono (Law.sizeLaw_apply_ne_top μ (m i) _)
      apply measure_mono
      intro t ht
      exact (hi.2.2.2.trans_lt ht).trans_le (by exact_mod_cast t.maxDegree_le_width)
    · exact Eventually.of_forall fun i => Law.sizeLaw_real_le_one μ (m i) _

/-- Height half of source `thm:critical_short_trees0`, with its printed proof. -/
theorem printed_short_height_subsequence (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧ ∃ m : ℕ → ℕ, StrictMono m ∧
      (∀ i, Law.Admissible μ (m i)) ∧
      Tendsto (fun i => (Law.sizeLaw μ (m i)
        {t : PlaneTree | (t.height : ℝ) < f (m i) * Real.log (m i : ℝ)}).toReal)
        atTop (𝓝 1) := by
  obtain ⟨μ, hc, m, hm, ha, hh, _⟩ := printed_short_wide_subsequence f hf
  exact ⟨μ, hc, m, hm, ha, hh⟩

/-- Source `thm:critical_short_trees0`, assembled through skew domination and
hub-tree compositions. Its conclusion agrees with `critical_short_wide`. -/
theorem critical_short_wide_printed (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧
      Filter.limsup (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) < f n * Real.log (n : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 ∧
      Filter.limsup (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (n : ℝ) / f n < (t.width : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 := by
  obtain ⟨μ, hc, m, hm, ha, hh, hw⟩ := printed_short_wide_subsequence f hf
  exact ⟨μ, hc,
    Law.sizeLaw_limsup_eq_one_of_subsequence μ
      (fun n => {t : PlaneTree | (t.height : ℝ) < f n * Real.log (n : ℝ)}) m hm ha hh,
    Law.sizeLaw_limsup_eq_one_of_subsequence μ
      (fun n => {t : PlaneTree | (n : ℝ) / f n < (t.width : ℝ)}) m hm ha hw⟩

end CriticalTrees.Optimality
