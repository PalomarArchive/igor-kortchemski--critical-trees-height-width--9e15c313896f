module

public import CriticalTrees.Tree.FoataFuchs.SamplingCounts
public import Mathlib.Data.Fintype.Fin

/-! # Sampling without replacement from the actual uniform word law -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem card_remainingPositions (l : ℕ) :
    (remainingPositions n l).card = n - 1 - l := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n - 1)))) (p := fun j => j.val < l)
  have heq : Finset.univ.filter (fun j : Fin (n - 1) => ¬ j.val < l) =
      remainingPositions n l := by ext j; simp [remainingPositions]
  rw [heq, Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Double-count word/remaining-position incidences. Symmetry supplies the
same coordinate count at every remaining position; no multinomial formula is
assumed. -/
theorem prefix_coordinate_count_balance (d : Fin n → ℕ) (p : List (Fin n))
    (k : Fin (n - 1)) (hk : p.length ≤ k.val) (i : Fin n) :
    (n - 1 - p.length) * ((prefixFinset d p).filter (fun w => w.val k = i)).card =
      (prefixFinset d p).card * (d i - p.count i) := by
  calc
    _ = ∑ j ∈ remainingPositions n p.length,
        ((prefixFinset d p).filter (fun w => w.val j = i)).card := by
      rw [Finset.sum_const_nat (m := ((prefixFinset d p).filter (fun w => w.val k = i)).card)]
      · rw [card_remainingPositions]
      · intro j hj
        exact card_prefix_coordinate_eq d p j k
          (Finset.mem_filter.mp hj).2 hk i
    _ = ∑ w ∈ prefixFinset d p,
        ((remainingPositions n p.length).filter (fun j => w.val j = i)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := Finset.sum_const_nat (fun w hw => card_remaining_occurrences d p w hw i)

theorem prefixFinset_nonempty_of_pos (d : Fin n → ℕ) (p : List (Fin n))
    (hp : 0 < uniformWordLaw d (prefixEvent d p)) : (prefixFinset d p).Nonempty := by
  by_contra h
  have hz : prefixFinset d p = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hs : prefixEvent d p = ∅ := by rw [← coe_prefixFinset, hz, Finset.coe_empty]
  simp [hs] at hp

/-- The exact sampling-without-replacement law, with the observed prefix
subtracted from the prescribed multiplicity and from the remaining length. -/
theorem cond_uniformWordLaw_coordinate (d : Fin n → ℕ) (_hd : ValidDegree d)
    (p : List (Fin n)) (k : Fin (n - 1)) (hk : k.val = p.length)
    (hp : 0 < uniformWordLaw d (prefixEvent d p)) (i : Fin n) :
    ProbabilityTheory.cond (uniformWordLaw d) (prefixEvent d p) {w | w.val k = i} =
      ((d i - p.count i : ℕ) : ℝ≥0∞) / ((n - 1 - p.length : ℕ) : ℝ≥0∞) := by
  rw [cond_uniformWordLaw_prefix d p hp, Measure.uniformOfFinset_apply]
  have hF : (prefixFinset d p).card ≠ 0 :=
    (Finset.card_pos.mpr (prefixFinset_nonempty_of_pos d p hp)).ne'
  have hN : n - 1 - p.length ≠ 0 := by have := k.isLt; omega
  rw [ENNReal.div_eq_div_iff (by exact_mod_cast hN) (by simp)
    (by exact_mod_cast hF) (by simp)]
  have hb := prefix_coordinate_count_balance d p k (by omega) i
  simp only [Set.mem_ofPred_eq]
  exact_mod_cast hb

end CriticalTrees.FoataFuchs
