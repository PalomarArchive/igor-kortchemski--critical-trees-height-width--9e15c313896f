module

public import CriticalTrees.Law.LabelingMaxDegree
public import CriticalTrees.Law.LabelingHeight
public import CriticalTrees.Probability.FiniteConditionalBound
public import CriticalTrees.Probability.UniformTransport
public import CriticalTrees.Tree.FoataFuchs.Word

/-! # Mixing upper height tails over the genuine labeled degree law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CriticalTrees.Optimality

theorem tall_height_le_small_degree_add (μ : PMF ℕ) (n : ℕ)
    (hn : Law.Admissible μ n) (D H r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ (d : Fin n → ℕ), FoataFuchs.ValidDegree d →
      (∃ a : Fin n, D < (d a : ℝ)) →
      ((Measure.uniformOfFinset (Law.degreeFinset d))
        {T : LabeledTree n | H ≤ (T.height : ℝ)}).toReal ≤ r) :
    (Law.sizeLaw μ n {t : PlaneTree | H ≤ (t.height : ℝ)}).toReal ≤
      (Law.sizeLaw μ n {t : PlaneTree | (t.maxDegree : ℝ) ≤ D}).toReal + r := by
  classical
  let : IsProbabilityMeasure (Law.labeledTreeLaw μ n) :=
    Law.isProbabilityMeasure_labeledTreeLaw μ hn
  let A : Set (LabeledTree n) := {T | H ≤ (T.height : ℝ)}
  let P : (Fin n → ℕ) → Prop := fun d => ∃ a, D < (d a : ℝ)
  have hcond : ∀ d, P d → 0 < Law.labeledTreeLaw μ n {T | T.degree = d} →
      (ProbabilityTheory.cond (Law.labeledTreeLaw μ n) {T | T.degree = d}) A ≤
        ENNReal.ofReal r := by
    intro d hgood hpos
    obtain ⟨T, hTd⟩ := nonempty_of_measure_ne_zero (ne_of_gt hpos)
    change T.degree = d at hTd
    have hd : FoataFuchs.ValidDegree d := by
      have hsum := T.sum_degree_add_one
      rwa [hTd] at hsum
    change (ProbabilityTheory.cond (Law.labeledTreeLaw μ n) (Law.degreeEvent d)) A ≤ _
    rw [Law.cond_labeledTreeLaw_degreeEvent μ n d hn hd hpos]
    let : IsProbabilityMeasure (Measure.uniformOfFinset (Law.degreeFinset d)) :=
      Probability.isProbabilityMeasure_uniformOfFinset _ ⟨T, by simp [Law.degreeFinset, hTd]⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hbound d hd hgood)
  have hmix := Probability.measure_le_bad_add_of_conditional_bound
    (Law.labeledTreeLaw μ n) LabeledTree.degree P A (ENNReal.ofReal r) hcond
  have hfinite : Law.labeledTreeLaw μ n {T | ¬ P T.degree} + ENNReal.ofReal r ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hfinite hmix
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr] at hreal
  have hheight : Law.labeledTreeLaw μ n A =
      Law.sizeLaw μ n {t : PlaneTree | H ≤ (t.height : ℝ)} :=
    Law.labeledTreeLaw_height_event μ n {h : ℕ | H ≤ (h : ℝ)}
  have hbad : Law.labeledTreeLaw μ n {T | ¬ P T.degree} =
      Law.sizeLaw μ n {t : PlaneTree | (t.maxDegree : ℝ) ≤ D} := by
    have hsets : {T : LabeledTree n | ¬ P T.degree} =
        {T | (T.maxDegree : ℝ) ≤ D} := by
      ext T
      simp only [Set.mem_ofPred_eq, P, T.exists_degree_gt_iff D, not_lt]
    rw [hsets]
    exact Law.labeledTreeLaw_maxDegree_event μ n {m : ℕ | (m : ℝ) ≤ D}
  rwa [hheight, hbad] at hreal

end CriticalTrees.Optimality
