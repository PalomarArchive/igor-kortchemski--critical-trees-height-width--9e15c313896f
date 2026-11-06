module

public import CriticalTrees.Tree.FoataFuchs.EncodeSourceState

/-! # Repeat-cut word slices start explored and continue through fresh vertices -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem word_slice_tail_position (w : Fin (n - 1) → Fin n) (a b : ℕ)
    (hab : a < b) (hbn : b ≤ n - 1) (u : Fin n)
    (hu : u ∈ (((List.ofFn w).drop a).take (b - a)).tail) :
    ∃ k : Fin (n - 1), a < k.val ∧ k.val < b ∧ w k = u := by
  let seg := ((List.ofFn w).drop a).take (b - a)
  have hlen : seg.length = b - a := by
    simp only [seg, List.length_take, List.length_drop, List.length_ofFn]
    omega
  obtain ⟨r, hr, hru⟩ := List.mem_iff_getElem.mp hu
  have hidx : r + 1 < seg.length := by
    change r < seg.tail.length at hr
    rw [List.length_tail] at hr
    omega
  let k : Fin (n - 1) := ⟨a + (r + 1), by rw [hlen] at hidx; omega⟩
  refine ⟨k, by dsimp [k]; omega, by dsimp [k]; rw [hlen] at hidx; omega, ?_⟩
  rw [List.getElem_tail, List.getElem_take, List.getElem_drop, List.getElem_ofFn] at hru
  exact hru

theorem sourceSlice_fresh_path (T : LabeledTree n) (d : Fin n → ℕ)
    (w : WordSpace d) (hn : 2 ≤ n) (hroot : T.root = w.val ⟨0, by omega⟩)
    (i : Fin (Compression.zeroLabels d).length) (a b : ℕ)
    (hab : a < b) (hbn : b ≤ n - 1)
    (hanchor : a = 0 ∨ IsRepeat w.val ⟨a, by omega⟩)
    (hnew : ∀ j : Fin (n - 1), a < j.val → j.val < b → ¬ IsRepeat w.val j) :
    ∃ Q : List (Fin n),
      (((List.ofFn w.val).drop a).take (b - a)) ++ [(Compression.zeroLabels d)[i.val]] =
        w.val ⟨a, by omega⟩ :: Q ∧
      w.val ⟨a, by omega⟩ ∈ sourceSeenBefore T d w.val i.val a ∧
      (∀ u ∈ Q, u ∉ sourceSeenBefore T d w.val i.val a) := by
  let seg := ((List.ofFn w.val).drop a).take (b - a)
  let leaf := (Compression.zeroLabels d)[i.val]
  have hseglen : seg.length = b - a := by
    simp only [seg, List.length_take, List.length_drop, List.length_ofFn]
    omega
  have hsegne : seg ≠ [] := by
    intro h
    rw [h, List.length_nil] at hseglen
    omega
  have hzero : 0 < seg.length := by rw [hseglen]; omega
  have hhead : (seg ++ [leaf]).head? = some (w.val ⟨a, by omega⟩) := by
    rw [List.head?_append_of_ne_nil _ hsegne, List.head?_eq_getElem?]
    rw [List.getElem?_eq_getElem hzero]
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rfl
  obtain ⟨Q, hQ⟩ := List.head?_eq_some_iff.mp hhead
  refine ⟨Q, hQ, ?_, ?_⟩
  · simp only [sourceSeenBefore, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
    left
    rcases hanchor with ha | hrepeat
    · left
      have hfin : (⟨a, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := Fin.ext ha
      rw [hfin, ← hroot]
    · right
      exact (isRepeat_iff_mem_take_ofFn w.val ⟨a, by omega⟩).mp hrepeat
  · intro u hu
    have htail : (seg ++ [leaf]).tail = Q := by rw [hQ]; rfl
    rw [← htail, List.tail_append_singleton_of_ne_nil hsegne] at hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨k, hak, hkb, hku⟩ := word_slice_tail_position w.val a b hab hbn u hu
      exact hku ▸ firstOccurrence_not_sourceSeenBefore T d w hn hroot i.val a k hak
        (hnew k hak hkb)
    · have huleaf : u = leaf := List.mem_singleton.mp hu
      exact huleaf.symm ▸ current_leaf_not_sourceSeenBefore T d w hn hroot i a

end CriticalTrees.FoataFuchs
