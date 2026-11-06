module

public import CriticalTrees.Universal.HighDegrees
public import CriticalTrees.Law.LabelingStatistics
public import Mathlib.Algebra.BigOperators.Fin

/-! # The high-degree exceptional event for actual uniformly labelled trees -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace CriticalTrees.Universal

theorem high_degree_list_sum_cast (K : ℕ) (ds : List ℕ) :
    (((ds.filter (fun k => K < k)).sum : ℕ) : ℝ) =
      (ds.map (fun k => if K < k then (k : ℝ) else 0)).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    by_cases hd : K < d <;> simp [hd, ih, Nat.cast_add]

theorem high_degree_ofFn_sum_cast {n : ℕ} (d : Fin n → ℕ) (K : ℕ) :
    ((((List.ofFn d).filter (fun k => K < k)).sum : ℕ) : ℝ) =
      ∑ i : Fin n, if K < d i then (d i : ℝ) else 0 := by
  rw [high_degree_list_sum_cast, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Actual labelling/forgetting preserves the high-degree mass event exactly. -/
theorem labeledTreeLaw_high_degree_bad (μ : PMF ℕ) (n K : ℕ) (β : ℝ) :
    Law.labeledTreeLaw μ n
        {T : LabeledTree n | β * (n : ℝ) < ∑ i : Fin n,
          if K < T.degree i then (T.degree i : ℝ) else 0} =
      Law.sizeLaw μ n {t : PlaneTree | β * (n : ℝ) <
        (((t.degrees.filter (fun k => K < k)).sum : ℕ) : ℝ)} := by
  let A : Set (Multiset ℕ) := {s | β * (n : ℝ) < (((s.filter (fun k => K < k)).sum : ℕ) : ℝ)}
  have h := (Law.labeledTreeLaw_degree_multiset_law μ n A).trans
    (Law.degree_multiset_law μ n A).symm
  simpa only [A, Set.mem_ofPred_eq, Multiset.filter_coe, Multiset.sum_coe,
    high_degree_ofFn_sum_cast] using h

/-- One positive cutoff makes the actual labelled exceptional mass negligible;
the cutoff is fixed before the final probability error tends to zero. -/
theorem exists_labeled_high_degree_mass_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℕ, 0 < K ∧ Tendsto
      (fun n : ℕ => (Law.labeledTreeLaw μ n
        {T : LabeledTree n | β * (n : ℝ) < ∑ i : Fin n,
          if K < T.degree i then (T.degree i : ℝ) else 0}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  obtain ⟨K, hK, hlim⟩ := exists_high_degree_mass_tendsto_zero μ hm hβ
  refine ⟨K, hK, ?_⟩
  simpa only [labeledTreeLaw_high_degree_bad] using hlim

end CriticalTrees.Universal
