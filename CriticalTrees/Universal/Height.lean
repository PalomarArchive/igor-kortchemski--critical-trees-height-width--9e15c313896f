module

public import CriticalTrees.Universal.HeightDegreeMass
public import CriticalTrees.Tree.FoataFuchs.EncodeBijection
public import CriticalTrees.Tree.FoataFuchs.HeightAsymptotic
public import CriticalTrees.Law.LabelingHeight
public import CriticalTrees.Law.SizeSupport
public import CriticalTrees.Probability.FiniteConditionalBound

/-! # Critical size-conditioned trees have superlogarithmic height in probability -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace CriticalTrees.Universal

/-- Mix the genuine uniform degree-fibre estimates, retaining the exceptional
high-degree mass event and conditioning only on positive-mass fibres. -/
theorem short_height_le_high_degree_bad_add (μ : PMF ℕ) (n : ℕ)
    (hn : Law.Admissible μ n) (K : ℕ) (β M r : ℝ)
    (hword : ∀ (d : Fin n → ℕ) (hd : FoataFuchs.ValidDegree d),
      (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n →
      (FoataFuchs.uniformWordLaw d
        {w | ((FoataFuchs.decode d hd w).val.height : ℝ) ≤ M * Real.log (n : ℝ)}).toReal ≤ r) :
    (Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) ≤ M * Real.log (n : ℝ)}).toReal ≤
      (Law.labeledTreeLaw μ n {T : LabeledTree n | β * (n : ℝ) <
        ∑ i : Fin n, if K < T.degree i then (T.degree i : ℝ) else 0}).toReal + max r 0 := by
  classical
  have := Law.isProbabilityMeasure_labeledTreeLaw μ hn
  let A : Set (LabeledTree n) := {T | (T.height : ℝ) ≤ M * Real.log (n : ℝ)}
  let P : (Fin n → ℕ) → Prop := fun d =>
    (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n
  have hcond : ∀ d, P d → 0 < Law.labeledTreeLaw μ n {T | T.degree = d} →
      (ProbabilityTheory.cond (Law.labeledTreeLaw μ n) {T | T.degree = d}) A ≤
        ENNReal.ofReal (max r 0) := by
    intro d hgood hpos
    obtain ⟨T, hTd⟩ := nonempty_of_measure_ne_zero (ne_of_gt hpos)
    have hd : FoataFuchs.ValidDegree d := by
      have hsum := T.sum_degree_add_one
      change T.degree = d at hTd
      rw [hTd] at hsum
      exact hsum
    have hpos' : 0 < Law.labeledTreeLaw μ n (Law.degreeEvent d) := hpos
    change (ProbabilityTheory.cond (Law.labeledTreeLaw μ n) (Law.degreeEvent d)) A ≤
      ENNReal.ofReal (max r 0)
    rw [Law.cond_labeledTreeLaw_degreeEvent μ n d hn hd hpos']
    have hmap := FoataFuchs.map_uniformWord_decode_general d hd
    have heval := congrArg (fun ν : Measure (LabeledTree n) => ν A) hmap
    rw [Measure.map_apply measurable_from_top (Set.to_countable A).measurableSet] at heval
    have htransport : Measure.uniformOfFinset (Law.degreeFinset d) A =
        FoataFuchs.uniformWordLaw d
          {w | ((FoataFuchs.decode d hd w).val.height : ℝ) ≤ M * Real.log (n : ℝ)} :=
      heval.symm
    rw [htransport]
    have : Nonempty (FoataFuchs.WordSpace d) := FoataFuchs.wordSpace_nonempty d hd
    have : IsProbabilityMeasure (FoataFuchs.uniformWordLaw d) :=
      Probability.isProbabilityMeasure_uniformOfFinset Finset.univ Finset.univ_nonempty
    rw [← ENNReal.ofReal_toReal (measure_ne_top (FoataFuchs.uniformWordLaw d) _)]
    exact ENNReal.ofReal_le_ofReal ((hword d hd hgood).trans (le_max_left r 0))
  have hmix := Probability.measure_le_bad_add_of_conditional_bound
    (Law.labeledTreeLaw μ n) LabeledTree.degree P A (ENNReal.ofReal (max r 0)) hcond
  have hfinite : Law.labeledTreeLaw μ n {T | ¬ P T.degree} + ENNReal.ofReal (max r 0) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hfinite hmix
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (le_max_right r 0)] at hreal
  have hheight : Law.labeledTreeLaw μ n A =
      Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) ≤ M * Real.log (n : ℝ)} :=
    Law.labeledTreeLaw_height_event μ n {h : ℕ | (h : ℝ) ≤ M * Real.log (n : ℝ)}
  rw [← hheight]
  simpa only [P, not_le] using hreal

/-- Source `Height = omega_P(log n)`, at every fixed positive logarithmic threshold. -/
theorem tendsto_short_height_probability_zero (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | (t.height : ℝ) ≤ M * Real.log (n : ℝ)}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  obtain ⟨β, hβ, hrates⟩ := FoataFuchs.exists_uniformWord_short_height_rate M hM
  obtain ⟨K, _, hbad⟩ := exists_labeled_high_degree_mass_tendsto_zero μ hm hβ.1
  obtain ⟨rate, hrate, hbound⟩ := hrates K
  have hmax : Tendsto (fun n : ℕ => max (rate n) 0) atTop (𝓝 0) := by
    simpa only [max_self] using hrate.max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hupper := hbad.add (hmax.mono_left
    (show Law.admissibleAtTop μ ≤ atTop from inf_le_left))
  have hadm : ∀ᶠ n in Law.admissibleAtTop μ, Law.Admissible μ n :=
    (eventually_principal.mpr (fun n hn => hn)).filter_mono inf_le_right
  have hbound' := hbound.filter_mono
    (show Law.admissibleAtTop μ ≤ atTop from inf_le_left)
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _
    (by simpa only [zero_add] using hupper)
  filter_upwards [hadm, hbound'] with n hn hword
  exact short_height_le_high_degree_bad_add μ n hn K β M (rate n) hword

/-- Exact divergence of height divided by `log n` in probability, along the
source's admissible sizes, for every real threshold. -/
theorem tendsto_height_div_log_probability_zero (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (M : ℝ) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | (t.height : ℝ) / Real.log (n : ℝ) ≤ M}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  have hpositive : 0 < max M 1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _
    (tendsto_short_height_probability_zero μ hm hpositive)
  filter_upwards [(eventually_ge_atTop 2).filter_mono
    (show Law.admissibleAtTop μ ≤ atTop from inf_le_left)] with n hn
  apply ENNReal.toReal_mono (Law.sizeLaw_apply_ne_top μ n _)
  apply measure_mono
  intro t ht
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
  exact ((div_le_iff₀ hlog).mp ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left M 1) hlog.le)

end CriticalTrees.Universal
