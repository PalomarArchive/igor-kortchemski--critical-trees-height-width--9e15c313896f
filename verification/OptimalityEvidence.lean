module

import CriticalTrees

open MeasureTheory Filter CriticalTrees
open scoped Topology
set_option pp.funBinderTypes true

-- Exact independently reviewed source-shaped target, with a kernel-checked proof.
example (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧
      Filter.limsup (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) < f n * Real.log (n : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 ∧
      Filter.limsup (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (n : ℝ) / f n < (t.width : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 := Optimality.critical_short_wide f hf

example (n : ℕ) (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : FoataFuchs.ValidDegree d)
    (v : Fin n) (L : ℕ) :
    ((Measure.uniformOfFinset (Law.degreeFinset d))
      {T : LabeledTree n | 2 * L + 1 < T.height}).toReal ≤
      (n : ℝ) ^ 2 * Real.exp (-(d v : ℝ) * (L : ℝ) / ((n : ℝ) - 1)) :=
  Optimality.fixed_degree_height_upper_tail hn d hd v L

#check @Optimality.critical_short_wide
#check @Optimality.fixed_degree_height_upper_tail
#check @Optimality.height_tail_le_degree_tail
#check @Optimality.short_height_ge_large_degree_sub
#check @Optimality.short_wide_subsequence_of_large_degree
#check @Law.labeledTreeLaw_maxDegree_event
#print Law.IsCritical
#print Law.admissibleAtTop
#print Law.sizeLaw
#print Law.degreeFinset
#print LabeledTree.degree
#print FoataFuchs.ValidDegree
#print PlaneTree.height
#print PlaneTree.width
#print PlaneTree.maxDegree
