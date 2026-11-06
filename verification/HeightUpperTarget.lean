module

import CriticalTrees
open MeasureTheory CriticalTrees
open scoped BigOperators
set_option pp.funBinderTypes true
-- Proposed sufficient upper tail for optimality, with an arbitrary marked label.
-- It would bypass the source stochastic-order theorem for the main result;
-- that theorem and the printed composition argument remain obligations.
#check (∀ (n : ℕ) (_hn : 2 ≤ n) (d : Fin n → ℕ) (_hd : FoataFuchs.ValidDegree d)
    (v : Fin n) (L : ℕ),
  ((Measure.uniformOfFinset (Law.degreeFinset d))
    {T : LabeledTree n | 2 * L + 1 < T.height}).toReal ≤
      (n : ℝ) ^ 2 * Real.exp (-(d v : ℝ) * (L : ℝ) / ((n : ℝ) - 1)))
#print FoataFuchs.ValidDegree
#print Law.degreeFinset
#print LabeledTree
#print LabeledTree.height
#check @FoataFuchs.wordTreeEquiv
#check @FoataFuchs.prefix_coordinate_count_balance

open Filter
open scoped Topology
-- Exact same-law source thm:critical_short_trees0, retaining both strict events.
#check (∀ f : ℕ → ℝ, Tendsto f atTop atTop →
  ∃ μ : PMF ℕ, Law.IsCritical μ ∧
    Filter.limsup (fun n =>
      (Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) < f n * Real.log (n : ℝ)}).toReal)
      (Law.admissibleAtTop μ) = 1 ∧
    Filter.limsup (fun n =>
      (Law.sizeLaw μ n {t : PlaneTree | (n : ℝ) / f n < (t.width : ℝ)}).toReal)
      (Law.admissibleAtTop μ) = 1)
