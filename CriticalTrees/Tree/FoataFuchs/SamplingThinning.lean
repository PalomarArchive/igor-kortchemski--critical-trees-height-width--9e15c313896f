module

public import CriticalTrees.Tree.FoataFuchs.GoodEstimate
public import CriticalTrees.Probability.FiniteThinningWeights

/-! # Nonnull actual prefixes and their finite good fractions -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem uniformWordLaw_singleton_pos (d : Fin n → ℕ) (w : WordSpace d) :
    0 < uniformWordLaw d {w} := by
  rw [uniformWordLaw, Measure.uniformOfFinset_apply_singleton]
  simp only [Finset.mem_univ, ite_true]
  exact ENNReal.inv_pos.mpr (by simp)

theorem prefixEvent_pos_of_mem (d : Fin n → ℕ) (p : List (Fin n))
    (w : WordSpace d) (hw : w ∈ prefixEvent d p) :
    0 < uniformWordLaw d (prefixEvent d p) := by
  exact lt_of_lt_of_le (uniformWordLaw_singleton_pos d w)
    (measure_mono (Set.singleton_subset_iff.mpr hw))

theorem actual_prefix_pos (d : Fin n → ℕ) (w : WordSpace d) (j : ℕ)
    (hj : j ≤ n - 1) :
    0 < uniformWordLaw d (prefixEvent d ((List.ofFn w.val).take j)) := by
  apply prefixEvent_pos_of_mem d _ w
  change (List.ofFn w.val).take ((List.ofFn w.val).take j).length =
    (List.ofFn w.val).take j
  simp only [List.length_take, List.length_ofFn, min_eq_left hj]

theorem goodFraction_prefix_eq_cond (d : Fin n → ℕ) (K : ℕ) (p : List (Fin n))
    (k : Fin (n - 1)) (hp : 0 < uniformWordLaw d (prefixEvent d p)) :
    Probability.goodFraction (prefixFinset d p) (fun w => GoodPosition d K w k) =
      (ProbabilityTheory.cond (uniformWordLaw d) (prefixEvent d p)
        {w | GoodPosition d K w k}).toNNReal := by
  rw [cond_uniformWordLaw_prefix d p hp, Measure.uniformOfFinset_apply,
    ENNReal.toNNReal_div]
  simp only [Set.mem_ofPred_eq, ENNReal.toNNReal_natCast, Probability.goodFraction]

theorem coin_le_goodFraction_prefix (d : Fin n → ℕ) (hd : ValidDegree d)
    (K : ℕ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
    (p : List (Fin n)) (k : Fin (n - 1)) (hk : k.val = p.length)
    (hprefix : (k.val + 1 : ℝ) ≤ δ * n)
    (hp : 0 < uniformWordLaw d (prefixEvent d p)) (coin : PMF Bool)
    (hcoin : (coin true).toReal ≤ 1 - β / (1 - δ) - δ * K / (1 - δ)) :
    (coin true).toNNReal ≤
      Probability.goodFraction (prefixFinset d p) (fun w => GoodPosition d K w k) := by
  rw [goodFraction_prefix_eq_cond d K p k hp]
  exact_mod_cast hcoin.trans
    (cond_uniformWordLaw_good_lower_bound d hd K β δ hβ hδ hδ1 hmass p k hk hprefix hp)

end CriticalTrees.FoataFuchs
