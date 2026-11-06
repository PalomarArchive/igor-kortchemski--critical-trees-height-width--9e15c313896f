module

public import CriticalTrees.Cauchy.HeightLimitEvent
public import CriticalTrees.Cauchy.HeightLimitProb
public import CriticalTrees.Cauchy.HeightLimitScale
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Height of Cauchy trees, conditional on the forest-height law

Height half of source `thm:heightCauchy0` (blueprint Section E, Lemmas 11–15), conditional on
the total-variation approximation `DTVLocConclusion` and on the two first-excursion height
estimates `hup`, `hlow` (blueprint Lemma 14; to be supplied by `ForestHeightLaw`).

The proof reduces the height deviation to five excursion events (`height_bad_le`), and
estimates each of them: the maximal weak law for the good event, Markov's inequality with
the expected reversed weak-record count for the hub depth, and `hup`/`hlow` with
`lem_cvproba` for the forest maxima.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Hub depth: the probability that the reversed weak-record count is large, eventually. -/
theorem hubDepth_prob_eventually (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a'' : ℕ → ℝ}
    (ha'' : IsStepQuantile μ a'') (ha : IsOffspringQuantile μ a) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ε * heightScale μ a n / 2 <
        ((reversedWeakRecordIndices (stepWord ω)).card : ℝ) + 1}).toReal ≤ η := by
  have hbt := centering_tendsto_atTop μ hμ ha'' (ha''.tendsto_atTop hμ)
  have hu := heightScale_mul_centering_div_tendsto_atTop μ hμ ha'' ha
  have hhT := heightScale_tendsto_atTop μ hμ ha'' ha
  filter_upwards [sum_progeny_tail_le μ hμ ha'', hbt.eventually_ge_atTop 1,
    hhT.eventually_ge_atTop (4 / ε), hu.eventually_ge_atTop (96 / (ε * η)),
    eventually_ge_atTop 2] with n hsum hb hh hun hn2
  set b := centering μ a'' n with hbdef
  set h := heightScale μ a n with hhdef
  have hbpos : 0 < b := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hεh : 4 ≤ ε * h := by
    have := mul_le_mul_of_nonneg_left hh hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  set t₀ : ℝ := ε * h / 2 - 1 with ht₀
  have ht₀pos : 0 < t₀ := by rw [ht₀]; linarith
  have ht₀4 : ε * h / 4 ≤ t₀ := by rw [ht₀]; linarith
  have hmarkov := prob_reversedWeakRecords_ge μ hμ.1 (n - 1) ht₀pos
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (le_trans hmarkov ?_)
  · intro ω hω
    show t₀ ≤ _
    have : ε * h / 2 < _ := hω
    rw [ht₀]; linarith
  · rw [div_le_iff₀ ht₀pos]
    have hnn : ∀ j ∈ Finset.range n,
        0 ≤ 1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal := by
      intro j _
      have hle : ∑ k ∈ Finset.range (j + 1), Law.sizeMass μ k ≤ 1 :=
        (ENNReal.sum_le_tsum _).trans (Law.tsum_sizeMass_le_one μ)
      have := ENNReal.toReal_mono ENNReal.one_ne_top hle
      rw [ENNReal.toReal_sum fun k _ => Law.sizeMass_ne_top μ k, ENNReal.toReal_one] at this
      linarith
    have hIcc : ∑ j ∈ Finset.Icc 1 (n - 1),
        (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal) ≤
        ∑ j ∈ Finset.range n, (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro j hj _; exact hnn j hj
    refine hIcc.trans (hsum.trans ?_)
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    set u := h * b / n with hudef
    have hupos : 0 < u := by rw [hudef]; positivity
    have hnb : (n : ℝ) / b = h / u := by rw [hudef]; field_simp
    have hU : 96 / (ε * η) ≤ u := hun
    have hUpos : 0 < 96 / (ε * η) := by positivity
    have h1 : 8 * Real.exp 1 * (n : ℝ) / b = 8 * Real.exp 1 * (h / u) := by
      rw [mul_div_assoc, hnb]
    have h2 : h / u ≤ h / (96 / (ε * η)) := div_le_div_of_nonneg_left hhpos.le hUpos hU
    have h3 : h / (96 / (ε * η)) = h * ε * η / 96 := by field_simp
    have h4 : 8 * Real.exp 1 * (h / u) ≤ 24 * (h * ε * η / 96) := by
      rw [← h3]
      nlinarith [Real.exp_pos 1, div_pos hhpos hupos]
    rw [h1]
    nlinarith [mul_pos hε hη, mul_pos hhpos (mul_pos hε hη)]


/-- Forest maxima, upper bound: from `hup` and `lem_cvproba`. -/
theorem forestUp_prob_eventually (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a'' : ℕ → ℝ}
    (ha'' : IsStepQuantile μ a'') (ha : IsOffspringQuantile μ a)
    (hup : ∀ m K h : ℕ, ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ∃ k < K, ∃ t, excursionTree? (stepWord ω) k = some t ∧ h ≤ t.height}).toReal
      ≤ (K : ℝ) * survival μ h) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ∃ k < ⌈2 * centering μ a'' n⌉₊, ∃ t, excursionTree? (stepWord ω) k = some t ∧
        ⌈(1 + ε / 2) * heightScale μ a n⌉₊ ≤ t.height}).toReal ≤ η := by
  have hbt := centering_tendsto_atTop μ hμ ha'' (ha''.tendsto_atTop hμ)
  have hT := (lem_cvproba μ hμ ha'' ha (half_pos hε)).1
  filter_upwards [hbt.eventually_ge_atTop 1, hT.eventually (Iio_mem_nhds (by positivity : 0 < η / 3))]
    with n hb hbs
  refine (hup (n - 1) _ _).trans ?_
  set b := centering μ a'' n
  set s := survival μ ⌈(1 + ε / 2) * heightScale μ a n⌉₊
  have hs0 : 0 ≤ s := survival_nonneg μ _
  have hceil : (⌈2 * b⌉₊ : ℝ) ≤ 3 * b := by
    have := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * b)).le
    linarith
  have hbs' : b * s < η / 3 := hbs
  nlinarith [mul_le_mul_of_nonneg_right hceil hs0]

/-- Forest maxima, lower bound: from `hlow` and `lem_cvproba`. -/
theorem forestLow_prob_eventually (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a'' : ℕ → ℝ}
    (ha'' : IsStepQuantile μ a'') (ha : IsOffspringQuantile μ a)
    (hlow : ∀ m K h : ℕ, ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ∀ k < K, ∃ t, excursionTree? (stepWord ω) k = some t ∧ t.height < h}).toReal
      ≤ (1 - survival μ h) ^ K) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ∀ k < ⌊centering μ a'' n / 4⌋₊, ∃ t, excursionTree? (stepWord ω) k = some t ∧
        t.height < ⌈(1 - ε / 2) * heightScale μ a n⌉₊}).toReal ≤ η := by
  have hbt := centering_tendsto_atTop μ hμ ha'' (ha''.tendsto_atTop hμ)
  have hT := (lem_cvproba μ hμ ha'' ha (half_pos hε)).2
  filter_upwards [hbt.eventually_ge_atTop 1, hT.eventually_ge_atTop (4 - 4 * Real.log η)]
    with n hb hbs
  refine (hlow (n - 1) _ _).trans ?_
  set b := centering μ a'' n
  set s := survival μ ⌈(1 - ε / 2) * heightScale μ a n⌉₊
  have hs0 : 0 ≤ s := survival_nonneg μ _
  have hs1 : s ≤ 1 := survival_le_one μ _
  set K := ⌊b / 4⌋₊ with hK
  have hKb : b / 4 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (1 - s) ^ K ≤ Real.exp (-s) ^ K :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-s)]) K
  have h2 : Real.exp (-s) ^ K = Real.exp (-(K * s)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : -(K * s) ≤ Real.log η := by
    have : b * s / 4 - s ≤ K * s := by nlinarith
    have hbs' : 4 - 4 * Real.log η ≤ b * s := hbs
    linarith
  calc (1 - s) ^ K ≤ Real.exp (-(K * s)) := h1.trans h2.le
    _ ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr h3
    _ = η := Real.exp_log hη

/-- Height half of source `thm:heightCauchy0`, conditional on the total-variation
approximation `thm:dTVLoc` and on the first-excursion height estimates (blueprint
Lemma 14: `forest_height_upper`, `forest_height_lower`). -/
theorem heightCauchy_height_of_dTVLoc_forest (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (hdtv : DTVLocConclusion μ)
    (hup : ∀ m K h : ℕ, ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ∃ k < K, ∃ t, excursionTree? (stepWord ω) k = some t ∧ h ≤ t.height}).toReal
      ≤ (K : ℝ) * survival μ h)
    (hlow : ∀ m K h : ℕ, ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ∀ k < K, ∃ t, excursionTree? (stepWord ω) k = some t ∧ t.height < h}).toReal
      ≤ (1 - survival μ h) ^ K)
    {a : ℕ → ℝ} (ha : IsOffspringQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal) atTop (𝓝 0) := by
  set a'' : ℕ → ℝ := fun n => a n - 1 with ha''def
  have ha'' : IsStepQuantile μ a'' := by
    refine ha.congr fun n => ?_
    simp only [ha''def]
    rw [stepTail_eq_offspringTail, sub_add_cancel]
  rw [tendsto_order]
  refine ⟨fun x hx => Eventually.of_forall fun n => lt_of_lt_of_le hx ENNReal.toReal_nonneg, ?_⟩
  intro δ hδ
  set η : ℝ := δ / 18 with hηdef
  have hη : 0 < η := by positivity
  set ε₀ : ℝ := min η (1 / 8) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hη (by norm_num)
  have hε₀η : ε₀ ≤ η := min_le_left _ _
  have hε₀8 : ε₀ ≤ 1 / 8 := min_le_right _ _
  have hbt := centering_tendsto_atTop μ hμ ha'' (ha''.tendsto_atTop hμ)
  have hhT := heightScale_tendsto_atTop μ hμ ha'' ha
  obtain ⟨hd, -⟩ := hdtv η hη
  filter_upwards [hd, maximal_weak_law μ hμ ha'' hε₀, hbt.eventually_ge_atTop 16,
    hhT.eventually_gt_atTop 0, eventually_ge_atTop 8,
    hubDepth_prob_eventually μ hμ ha'' ha hε hη,
    forestUp_prob_eventually μ hμ ha'' ha hup hε hη,
    forestLow_prob_eventually μ hμ ha'' ha hlow hε hη] with n hdn hmwl hb hh hn8 hPd hPup hPlow
  have hPO := (hmwl (n - 1) (by omega)).trans hε₀η
  have := height_bad_le μ hn8 hb hε₀ hε₀8 hh hε hdn hPO hPd hPup hPlow
  have h18 : 17 * η < δ := by rw [hηdef]; linarith
  linarith

end CriticalTrees.Cauchy
