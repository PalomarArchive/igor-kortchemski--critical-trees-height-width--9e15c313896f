module

public import CriticalTrees.Tree.FoataFuchs.DecodeConstruction

/-! # Coverage and compressed source leaf indices of the actual decoder -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem decodes_attachmentEquiv (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (T : LabeledTree n) (hT : Decodes w T) :
    ∃ e : Fin (n - 1) ≃ {v : Fin n // v ≠ T.root},
      ∀ k : Fin (n - 1), stepTarget d w.val k = some (e k).val := by
  have hnpos := (Compression.positiveCount_bounds d hd).1
  by_cases hn : n = 1
  · subst n
    let : IsEmpty {v : Fin 1 // v ≠ T.root} :=
      ⟨fun v => v.property (Subsingleton.elim _ _)⟩
    let : IsEmpty (Fin (1 - 1)) := ⟨fun k => Fin.elim0 k⟩
    refine ⟨Equiv.equivOfIsEmpty _ _, ?_⟩
    intro k
    exact Fin.elim0 k
  · have hn2 : 2 ≤ n := by omega
    have hr := hT.2.1 hn2
    let e : Fin (n - 1) ≃ {v : Fin n // v ≠ T.root} := (attachmentEquiv d hd w hn2).trans
      (Equiv.subtypeEquivRight (fun v => by rw [hr]))
    refine ⟨e, ?_⟩
    intro k
    exact stepTarget_attachment d hd w k

theorem stableLabels_of_compressed (d : Fin n → ℕ) (hc : IsCompressed d) :
    Compression.stableLabels d = List.finRange n := by
  have hs : (Compression.stableLabels d).SortedLT := by
    apply List.sortedLT_append.mpr
    refine ⟨Compression.sorted_positiveLabels d, Compression.sorted_zeroLabels d, ?_⟩
    intro a ha b hb
    have ha' := (hc a).mp ((Compression.mem_positiveLabels d a).mp ha)
    have hb' : Compression.positiveCount d ≤ b.val := by
      have hzero := (Compression.mem_zeroLabels d b).mp hb
      by_contra h
      have hlt : b.val < Compression.positiveCount d := by omega
      exact (hc b).mpr hlt hzero
    change a.val < b.val
    omega
  apply hs.eq_of_mem_iff (List.sortedLT_finRange n)
  intro v
  simp

theorem zeroLabels_getElem_val_of_compressed (d : Fin n → ℕ) (hc : IsCompressed d)
    (i : ℕ) (hi : i < (Compression.zeroLabels d).length) :
    ((Compression.zeroLabels d)[i]).val = Compression.positiveCount d + i := by
  have hlen := length_zeroLabels d
  have hib : Compression.positiveCount d + i < n := by omega
  have heq := congrArg
    (fun l : List (Fin n) => l[Compression.positiveCount d + i]?)
    (stableLabels_of_compressed d hc)
  have hfin : Compression.positiveCount d + i < (List.finRange n).length := by
    simpa using hib
  rw [Compression.stableLabels, List.getElem?_append_right (by
    rw [Compression.length_positiveLabels]; omega)] at heq
  simp only [Compression.length_positiveLabels, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hfin] at heq
  have hval := congrArg (fun v : Fin n => v.val) (Option.some.inj heq)
  simpa using hval

theorem stepTarget_eq_nextLeaf?_of_cut (d : Fin n → ℕ)
    (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) (hk : ¬ NextIsNew w k) :
    stepTarget d w k = nextLeaf? d w k := by
  unfold stepTarget
  cases hn : nextPosition? k with
  | none => rfl
  | some j =>
    have hj : IsRepeat w j := by
      simpa only [NextIsNew, hn, not_not] using hk
    simp only [ite_eq_left hj]

/-- The source leaf `m+i` in zero-based labels, including the terminal edge. -/
theorem stepTarget_compressed_leaf (d : Fin n → ℕ) (hd : ValidDegree d)
    (hc : IsCompressed d) (w : WordSpace d) (k : Fin (n - 1))
    (hk : ¬ NextIsNew w.val k) :
    ∃ v : Fin n, stepTarget d w.val k = some v ∧
      v.val = Compression.positiveCount d + repeatsThrough w.val k := by
  have hi := repeatsThrough_lt_zeroLabels d hd w k
  refine ⟨(Compression.zeroLabels d)[repeatsThrough w.val k], ?_,
    zeroLabels_getElem_val_of_compressed d hc _ hi⟩
  rw [stepTarget_eq_nextLeaf?_of_cut d w.val k hk]
  exact List.getElem?_eq_getElem hi

end CriticalTrees.FoataFuchs
