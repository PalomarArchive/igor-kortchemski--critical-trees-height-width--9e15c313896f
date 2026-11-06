module

public import CriticalTrees.Law.LabelingStatistics
public import CriticalTrees.Tree.DegreeBound

/-! # Uniform labeling preserves the actual maximal degree -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees

namespace LabeledTree

def maxDegree {n : ℕ} (T : LabeledTree n) : ℕ := Finset.univ.sup T.degree

theorem degree_le_maxDegree {n : ℕ} (T : LabeledTree n) (i : Fin n) :
    T.degree i ≤ T.maxDegree := Finset.le_sup (Finset.mem_univ i)

theorem exists_degree_eq_maxDegree {n : ℕ} (T : LabeledTree n) :
    ∃ i : Fin n, T.degree i = T.maxDegree := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨T.root, Finset.mem_univ _⟩ T.degree
  exact ⟨i, hi.symm⟩

theorem exists_degree_gt_iff {n : ℕ} (T : LabeledTree n) (r : ℝ) :
    (∃ i : Fin n, r < (T.degree i : ℝ)) ↔ r < (T.maxDegree : ℝ) := by
  constructor
  · rintro ⟨i, hi⟩
    exact hi.trans_le (by exact_mod_cast T.degree_le_maxDegree i)
  · intro h
    obtain ⟨i, hi⟩ := T.exists_degree_eq_maxDegree
    exact ⟨i, by rwa [hi]⟩

end LabeledTree

namespace LabeledPlaneTree

theorem forget_maxDegree {n : ℕ} (p : LabeledPlaneTree n) :
    p.forget.maxDegree = p.tree.maxDegree := by
  have hmem (k : ℕ) : k ∈ p.tree.degrees ↔ ∃ i : Fin n, p.forget.degree i = k := by
    have h := congrArg (fun M : Multiset ℕ => k ∈ M) p.degree_multiset_eq
    simpa only [Multiset.mem_coe, List.mem_ofFn] using h.symm.to_iff
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    apply (p.tree.maxDegree_le_iff_forall_mem_degrees p.tree.maxDegree).mp le_rfl
    exact (hmem _).mpr ⟨i, rfl⟩
  · apply (p.tree.maxDegree_le_iff_forall_mem_degrees _).mpr
    intro k hk
    obtain ⟨i, rfl⟩ := (hmem k).mp hk
    exact p.forget.degree_le_maxDegree i

end LabeledPlaneTree

namespace Law

theorem map_labeledTreeLaw_maxDegree (μ : PMF ℕ) (n : ℕ) :
    Measure.map LabeledTree.maxDegree (labeledTreeLaw μ n) =
      Measure.map PlaneTree.maxDegree (sizeLaw μ n) := by
  rw [labeledTreeLaw, Measure.map_map measurable_from_top measurable_from_top,
    ← map_labeledPlaneLaw_tree μ n,
    Measure.map_map measurable_from_top measurable_from_top]
  congr 1
  funext p
  exact p.forget_maxDegree

theorem labeledTreeLaw_maxDegree_event (μ : PMF ℕ) (n : ℕ) (A : Set ℕ) :
    labeledTreeLaw μ n {T | T.maxDegree ∈ A} = sizeLaw μ n {t | t.maxDegree ∈ A} := by
  have h := congrArg (fun ν : Measure ℕ => ν A) (map_labeledTreeLaw_maxDegree μ n)
  simpa only [Measure.map_apply measurable_from_top A.to_countable.measurableSet, Set.preimage] using h

end Law
end CriticalTrees
