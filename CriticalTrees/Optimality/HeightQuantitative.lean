module

public import CriticalTrees.Optimality.FixedDegreeHeightUpper
public import CriticalTrees.Optimality.HeightCeilParameters
public import CriticalTrees.Optimality.HeightMixture
public import CriticalTrees.Law.CompressionCoupling

/-! # Quantitative height control from the actual maximal-degree law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CriticalTrees.Optimality

theorem height_tail_le_degree_tail (μ : PMF ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hadm : Law.Admissible μ n) (g : ℝ) (hg : 0 < g) :
    (Law.sizeLaw μ n {t : PlaneTree | 6 * g * Real.log (n : ℝ) + 3 ≤ (t.height : ℝ)}).toReal ≤
      (Law.sizeLaw μ n {t : PlaneTree | (t.maxDegree : ℝ) ≤ (n : ℝ) / g}).toReal +
        1 / (n : ℝ) := by
  apply tall_height_le_small_degree_add μ n hadm _ _ _ (by positivity)
  intro d hd ⟨a, ha⟩
  let L := Nat.ceil (3 * (n : ℝ) * Real.log (n : ℝ) / (d a : ℝ))
  obtain ⟨hthreshold, hdecay⟩ := heightCeil_parameters n hn g (d a : ℝ) hg ha
  let : IsProbabilityMeasure (Measure.uniformOfFinset (Law.degreeFinset d)) :=
    Probability.isProbabilityMeasure_uniformOfFinset _ (Law.degreeFinset_nonempty_of_valid d hd)
  have hsub : {T : LabeledTree n | 6 * g * Real.log (n : ℝ) + 3 ≤ (T.height : ℝ)} ⊆
      {T : LabeledTree n | 2 * L + 1 < T.height} := by
    intro T hT
    change 6 * g * Real.log (n : ℝ) + 3 ≤ (T.height : ℝ) at hT
    have hreal : (2 : ℝ) * (L : ℝ) + 1 < (T.height : ℝ) := hthreshold.trans_le hT
    exact_mod_cast hreal
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    ((fixed_degree_height_upper_tail hn d hd a L).trans hdecay)

theorem short_height_ge_large_degree_sub (μ : PMF ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hadm : Law.Admissible μ n) (g H : ℝ) (hg : 0 < g)
    (hH : 6 * g * Real.log (n : ℝ) + 3 ≤ H) :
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
  have hsub : Aᶜ ⊆ {t : PlaneTree | 6 * g * Real.log (n : ℝ) + 3 ≤ (t.height : ℝ)} := by
    intro t ht
    change ¬ (t.height : ℝ) < H at ht
    exact hH.trans (le_of_not_gt ht)
  have hbad : {t : PlaneTree | (t.maxDegree : ℝ) ≤ (n : ℝ) / g} = Bᶜ := by
    ext t
    simp [B]
  have hbound := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (height_tail_le_degree_tail μ n hn hadm g hg)
  rw [hbad, hAc, hBc] at hbound
  change (Law.sizeLaw μ n B).toReal - 1 / (n : ℝ) ≤ (Law.sizeLaw μ n A).toReal
  linarith

end CriticalTrees.Optimality
