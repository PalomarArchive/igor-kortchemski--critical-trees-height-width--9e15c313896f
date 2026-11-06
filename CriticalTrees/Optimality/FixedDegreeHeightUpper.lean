module

public import CriticalTrees.Tree.ParentHeightCount
public import CriticalTrees.Tree.FoataFuchs.PrefixAvoidance
import Mathlib.Tactic.Ring

/-! # An upper height tail for the actual uniform fixed-degree tree law

The proof counts parent assignments with a simple marked-label-avoiding path.
It uses the Foata--Fuchs bijection for the exact fibre count, without a
stochastic-order assumption or a deterministic claim about word gaps.
-/

@[expose] public section

open MeasureTheory CriticalTrees.FoataFuchs
open scoped ENNReal

namespace CriticalTrees.Optimality

theorem fixed_degree_height_upper_tail {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ)
    (hd : FoataFuchs.ValidDegree d) (a : Fin n) (L : ℕ) :
    ((Measure.uniformOfFinset (Law.degreeFinset d))
      {T : LabeledTree n | 2 * L + 1 < T.height}).toReal ≤
      (n : ℝ) ^ 2 * Real.exp (-(d a : ℝ) * (L : ℝ) / ((n : ℝ) - 1)) := by
  classical
  by_cases hL : L ≤ n - 1
  · let : Nonempty (WordSpace d) := wordSpace_nonempty d hd
    have hcpos : (0 : ℝ) < Fintype.card (WordSpace d) := by
      exact_mod_cast Fintype.card_pos
    have hsets : (Finset.univ.filter (fun w : WordSpace d =>
        ∀ i : Fin L, w.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hL⟩ ≠ a)) =
        avoidPrefixFinset d a L := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_avoidPrefixFinset]
      constructor
      · intro h i hi
        exact h ⟨i.val, hi⟩
      · intro h i
        exact h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hL⟩ i.isLt
    have hcount := ParentAssignment.card_tall_decoded_words_le hn d hd a hL
    rw [hsets] at hcount
    have hcountR : ((Finset.univ.filter (fun w : WordSpace d =>
        2 * L + 1 < (decode d hd w).val.height)).card : ℝ) ≤
        (n : ℝ) ^ 2 * ((avoidPrefixFinset d a L).card : ℝ) := by
      exact_mod_cast hcount
    have hdecay := avoidPrefix_card_le_exp d hd hn a L hL
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [hcast] at hdecay
    have hprob : ((Measure.uniformOfFinset (Law.degreeFinset d))
        {T : LabeledTree n | 2 * L + 1 < T.height}).toReal =
        ((Finset.univ.filter (fun w : WordSpace d =>
          2 * L + 1 < (decode d hd w).val.height)).card : ℝ) /
            (Fintype.card (WordSpace d) : ℝ) := by
      rw [← map_uniformWord_decode_general d hd,
        Measure.map_apply measurable_from_top (Set.to_countable _).measurableSet,
        Measure.uniformOfFinset_apply]
      simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Finset.card_univ,
        Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hprob]
    apply (div_le_iff₀ hcpos).mpr
    calc
      _ ≤ (n : ℝ) ^ 2 * (Real.exp (-(d a : ℝ) * (L : ℝ) / ((n : ℝ) - 1)) *
          (Fintype.card (WordSpace d) : ℝ)) :=
        hcountR.trans (mul_le_mul_of_nonneg_left hdecay (sq_nonneg _))
      _ = _ := by ring
  · have hempty : {T : LabeledTree n | 2 * L + 1 < T.height} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := T.height_lt_size
      omega
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    positivity

end CriticalTrees.Optimality
