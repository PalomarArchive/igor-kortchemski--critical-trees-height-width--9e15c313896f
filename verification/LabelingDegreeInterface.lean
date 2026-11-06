module

import CriticalTrees.Law.LabelingStatistics
import CriticalTrees.Tree.FoataFuchs.Word

set_option linter.unusedVariables false
open CriticalTrees MeasureTheory
open scoped BigOperators

-- Actual tree sampling is invariant under any bijective renaming of labels.
#check (∀ (μ : PMF ℕ) (n : ℕ) (σ : Equiv.Perm (Fin n)),
  Measure.map (fun T : LabeledTree n => T.relabel σ) (Law.labeledTreeLaw μ n) =
    Law.labeledTreeLaw μ n)

-- The entire ordered labelled vector, not only its multiset.
#check (∀ (μ : PMF ℕ) (n : ℕ),
  Measure.map LabeledTree.degree (Law.labeledTreeLaw μ n) =
    ProbabilityTheory.cond (Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n))

-- The source finite-word cardinality, including the empty singleton word.
-- Kept as a separate obligation, not supplied as an assumption to the decoder.
#check (∀ {n : ℕ} (d : Fin n → ℕ), FoataFuchs.ValidDegree d →
  Nat.card (FoataFuchs.WordSpace d) = (n - 1).factorial / ∏ i : Fin n, (d i).factorial)
