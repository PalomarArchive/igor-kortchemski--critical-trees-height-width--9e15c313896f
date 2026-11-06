module

import CriticalTrees.Law.Labeling

open MeasureTheory CriticalTrees
open scoped ENNReal BigOperators

-- Exact source-facing targets for independent early review; no proof assumptions.
#check ∀ (μ : PMF ℕ) (n : ℕ),
  Measure.map LabeledPlaneTree.tree (Law.labeledPlaneLaw μ n) = Law.sizeLaw μ n
#check ∀ (μ : PMF ℕ) (n : ℕ) (hn : Law.Admissible μ n),
  IsProbabilityMeasure (Law.labeledTreeLaw μ n)
#check ∀ (μ : PMF ℕ) (n : ℕ) (p : LabeledPlaneTree n),
  Law.labeledPlaneLaw μ n {p} = p.tree.weight μ /
    ((n.factorial : ℝ≥0∞) * Law.sizeMass μ n)
#check ∀ (μ : PMF ℕ) (n : ℕ) (T : LabeledTree n),
  Law.labeledTreeLaw μ n {T} =
    (∏ i : Fin n, (T.degree i).factorial : ℕ) * (∏ i : Fin n, μ (T.degree i)) /
      ((n.factorial : ℝ≥0∞) * Law.sizeMass μ n)
#check ∀ (μ : PMF ℕ) (n : ℕ) (d : Fin n → ℕ)
  (hn : Law.Admissible μ n) (hd : (∑ i : Fin n, d i) + 1 = n)
  (hpos : 0 < Law.labeledTreeLaw μ n (Law.degreeEvent d)),
  ProbabilityTheory.cond (Law.labeledTreeLaw μ n) (Law.degreeEvent d) =
    Measure.uniformOfFinset (Law.degreeFinset d)
