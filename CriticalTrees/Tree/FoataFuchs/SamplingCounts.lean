module

public import CriticalTrees.Tree.FoataFuchs.SamplingPerm

/-! # Exact remaining multiplicities and exchangeability after a word prefix -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

private theorem mem_take_finRange {m l : ℕ} (j : Fin m) :
    j ∈ (List.finRange m).take l ↔ j.val < l := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i, hi, hij⟩
    simp only [List.length_finRange] at hi
    have hv : i = j.val := by simpa using congrArg Fin.val hij
    omega
  · intro hj
    refine ⟨j.val, by simp; omega, ?_⟩
    simp

theorem card_prefix_occurrences (w : Fin (n - 1) → Fin n) (l : ℕ) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin (n - 1) => j.val < l ∧ w j = i)).card =
      ((List.ofFn w).take l).count i := by
  have hof : List.ofFn w = (List.finRange (n - 1)).map w := List.ofFn_comp' id w
  rw [hof, ← List.map_take, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).take.filter _),
    List.toFinset_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    mem_take_finRange, Function.comp_apply, beq_iff_eq]

def remainingPositions (n l : ℕ) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun j => l ≤ j.val)

theorem card_remaining_occurrences (d : Fin n → ℕ) (p : List (Fin n))
    (w : WordSpace d) (hw : w ∈ prefixFinset d p) (i : Fin n) :
    ((remainingPositions n p.length).filter (fun j => w.val j = i)).card =
      d i - p.count i := by
  have hp : (List.ofFn w.val).take p.length = p := (mem_prefixFinset d p w).mp hw
  have hpre := card_prefix_occurrences w.val p.length i
  rw [hp] at hpre
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun j : Fin (n - 1) => w.val j = i))
    (p := fun j => j.val < p.length)
  have ha : (Finset.univ.filter (fun j : Fin (n - 1) => w.val j = i)).filter
      (fun j => j.val < p.length) =
      Finset.univ.filter (fun j => j.val < p.length ∧ w.val j = i) := by
    ext j
    simp [and_comm]
  have hb : (Finset.univ.filter (fun j : Fin (n - 1) => w.val j = i)).filter
      (fun j => ¬ j.val < p.length) =
      (remainingPositions n p.length).filter (fun j => w.val j = i) := by
    ext j
    simp [remainingPositions, and_comm]
  rw [ha, hb, hpre, w.property i] at hsplit
  omega

theorem card_prefix_coordinate_eq (d : Fin n → ℕ) (p : List (Fin n))
    (k j : Fin (n - 1)) (hk : p.length ≤ k.val) (hj : p.length ≤ j.val)
    (i : Fin n) :
    ((prefixFinset d p).filter (fun w => w.val k = i)).card =
      ((prefixFinset d p).filter (fun w => w.val j = i)).card := by
  let σ := Equiv.swap k j
  have hfix : ∀ a : Fin (n - 1), a.val < p.length → σ a = a := by
    intro a ha
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> subst a <;> omega
  apply Finset.card_equiv (reindexWord d σ)
  intro w
  simp only [Finset.mem_filter, reindexWord_mem_prefix d σ p hfix,
    reindexWord_apply]
  simp [σ]

end CriticalTrees.FoataFuchs
