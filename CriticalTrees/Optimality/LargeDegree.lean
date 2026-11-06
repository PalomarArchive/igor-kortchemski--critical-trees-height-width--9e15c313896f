module

public import CriticalTrees.Optimality.SparseDegreeBound
public import CriticalTrees.Law.SubsequenceMaxDegree

/-! # A critical law with arbitrarily large maximal degrees along a subsequence

This proves source `prop:largedegree`, preserving its strict event and allowing
an arbitrary function tending to infinity. The constructed single law also has
positive zero and unary atoms, so all selected sizes are genuinely admissible.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Optimality

theorem large_degree_subsequence (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧ μ 0 ≠ 0 ∧ μ 1 ≠ 0 ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, Law.Admissible μ (n i)) ∧
        Tendsto (fun i => (Law.sizeLaw μ (n i)
          {t : PlaneTree | (n i : ℝ) / f (n i) < (t.maxDegree : ℝ)}).toReal)
          atTop (𝓝 1) := by
  let C := sparseChainOf f hf
  have h0 : C.offspringLaw 0 ≠ 0 := by rw [C.offspringLaw_zero]; norm_num
  refine ⟨C.offspringLaw, C.offspringLaw_critical, h0,
    ne_of_gt C.offspringLaw_one_pos, sparseTreeSize C, sparseTreeSize_strictMono C,
    sparseTreeSize_admissible C, ?_⟩
  have hn : StrictMono (fun i => (C.stage (i + 1)).cutoff) :=
    strictMono_nat_of_lt_succ fun i => C.growth (i + 1)
  exact Law.tendsto_sizeLaw_maxDegree_strict_of_cutoffs C.offspringLaw
    (sparseTreeSize C) (fun i => (C.stage (i + 1)).cutoff) hn.tendsto_atTop
    (sparseTreeSize_admissible C) f (sparseTreeSize_strict_threshold f hf)
    (sparseChainOf_maxDegree_bound f hf)

/-- Exact strict-event, admissible-filter form of source `prop:largedegree`. -/
theorem large_degree_limsup (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧
      Filter.limsup (fun n => (Law.sizeLaw μ n
        {t : PlaneTree | (n : ℝ) / f n < (t.maxDegree : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 := by
  obtain ⟨μ, hcritical, _, _, n, hn, hadm, hlim⟩ := large_degree_subsequence f hf
  exact ⟨μ, hcritical, Law.sizeLaw_limsup_eq_one_of_subsequence μ
    (fun k => {t : PlaneTree | (k : ℝ) / f k < (t.maxDegree : ℝ)}) n hn hadm hlim⟩

end CriticalTrees.Optimality
