module

public import CriticalTrees.Tree.FoataFuchs.EncodeReversePaths
public import CriticalTrees.Tree.FoataFuchs.EncodeStepTarget

/-! # Actual explored word labels and terminal leaves at a source cut -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

def sourceSeenBefore (T : LabeledTree n) (d : Fin n → ℕ)
    (w : Fin (n - 1) → Fin n) (i a : ℕ) : Finset (Fin n) :=
  {T.root} ∪ ((List.ofFn w).take a).toFinset ∪ ((Compression.zeroLabels d).take i).toFinset

@[simp] theorem sourceSeenBefore_zero (T : LabeledTree n) (d : Fin n → ℕ)
    (w : Fin (n - 1) → Fin n) : sourceSeenBefore T d w 0 0 = {T.root} := by
  simp only [sourceSeenBefore, List.take_zero, List.toFinset_nil, Finset.union_empty]

theorem sourceSeenBefore_update (T : LabeledTree n) (d : Fin n → ℕ)
    (w : Fin (n - 1) → Fin n) (i a b : ℕ) (hab : a ≤ b)
    (hi : i < (Compression.zeroLabels d).length) :
    sourceSeenBefore T d w (i + 1) b = sourceSeenBefore T d w i a ∪
      ((((List.ofFn w).drop a).take (b - a)) ++ [(Compression.zeroLabels d)[i]]).toFinset := by
  have htake : (List.ofFn w).take b = (List.ofFn w).take a ++
      ((List.ofFn w).drop a).take (b - a) := by
    have hsum : a + (b - a) = b := by omega
    conv_lhs => rw [← hsum, List.take_add]
  simp only [sourceSeenBefore, htake, List.take_succ_eq_append_getElem hi,
    List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
  ac_rfl

theorem word_label_not_earlier_leaves (d : Fin n → ℕ) (w : WordSpace d)
    (i : ℕ) (j : Fin (n - 1)) : w.val j ∉ (Compression.zeroLabels d).take i := by
  intro h
  have hmem := List.mem_of_mem_take h
  exact word_degree_ne_zero d w j ((Compression.mem_zeroLabels d _).mp hmem)

theorem firstOccurrence_not_sourceSeenBefore (T : LabeledTree n) (d : Fin n → ℕ)
    (w : WordSpace d) (hn : 2 ≤ n) (hroot : T.root = w.val ⟨0, by omega⟩)
    (i a : ℕ) (j : Fin (n - 1)) (haj : a < j.val) (hj : ¬ IsRepeat w.val j) :
    w.val j ∉ sourceSeenBefore T d w.val i a := by
  intro h
  simp only [sourceSeenBefore, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at h
  rcases h with (hrootlabel | hword) | hleaf
  · apply hj
    refine ⟨⟨0, by omega⟩, by change 0 < j.val; omega, ?_⟩
    exact (hrootlabel.trans hroot).symm
  · obtain ⟨k, hk, hkj⟩ := List.mem_take_iff_getElem.mp hword
    have hkn : k < n - 1 := by simp only [List.length_ofFn] at hk; omega
    apply hj
    refine ⟨⟨k, hkn⟩, by change k < j.val; omega, ?_⟩
    simpa only [List.getElem_ofFn] using hkj
  · exact word_label_not_earlier_leaves d w i j hleaf

theorem current_leaf_not_sourceSeenBefore (T : LabeledTree n) (d : Fin n → ℕ)
    (w : WordSpace d) (hn : 2 ≤ n) (hroot : T.root = w.val ⟨0, by omega⟩)
    (i : Fin (Compression.zeroLabels d).length) (a : ℕ) :
    (Compression.zeroLabels d)[i.val] ∉ sourceSeenBefore T d w.val i.val a := by
  let leaf := (Compression.zeroLabels d)[i.val]
  have hl0 : d leaf = 0 := (Compression.mem_zeroLabels _ _).mp (List.getElem_mem i.isLt)
  intro h
  simp only [sourceSeenBefore, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at h
  rcases h with (hr | hw) | hz
  · have hpos := word_degree_ne_zero d w ⟨0, by omega⟩
    have heq : leaf = w.val ⟨0, by omega⟩ := hr.trans hroot
    exact hpos (heq ▸ hl0)
  · obtain ⟨k, hk, hkval⟩ := List.mem_take_iff_getElem.mp hw
    have hkn : k < n - 1 := by simp only [List.length_ofFn] at hk; omega
    have heq : w.val ⟨k, hkn⟩ = leaf := by simpa only [List.getElem_ofFn] using hkval
    exact word_degree_ne_zero d w ⟨k, hkn⟩ (heq.symm ▸ hl0)
  · obtain ⟨k, hk, hkval⟩ := List.mem_take_iff_getElem.mp hz
    have hki : k = i.val := (Compression.nodup_zeroLabels d).getElem_inj_iff.mp hkval
    omega

end CriticalTrees.FoataFuchs
