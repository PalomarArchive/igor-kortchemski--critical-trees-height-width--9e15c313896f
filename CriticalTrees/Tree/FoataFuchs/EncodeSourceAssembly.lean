module

public import CriticalTrees.Tree.FoataFuchs.EncodeSourceMatch
public import CriticalTrees.Tree.FoataFuchs.EncodeSourceBounds
public import CriticalTrees.Tree.FoataFuchs.SourceCutFacts

/-! # The exact reverse cut-index induction, separated from forward path edges -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- Assemble the concrete encoder list from genuine source-path edges.
The source application must discharge `hedges` from the actual decoder rule;
this helper alone is not a decoder inverse theorem. -/
theorem encodeList_eq_of_source_edges (T : LabeledTree n) (w : WordSpace T.degree)
    (hn : 2 ≤ n) (hroot : T.root = w.val ⟨0, by omega⟩)
    (hedges : ∀ (i : Fin (Compression.zeroLabels T.degree).length) (a b : ℕ),
      (pathCuts w.val)[i.val]? = some a → (pathCuts w.val)[i.val + 1]? = some b →
      ∀ u v,
        (u, v) ∈ ((((List.ofFn w.val).drop a).take (b - a)) ++
          [(Compression.zeroLabels T.degree)[i.val]]).zip
            ((((List.ofFn w.val).drop a).take (b - a)) ++
              [(Compression.zeroLabels T.degree)[i.val]]).tail →
        v ≠ T.root ∧ T.parent v = u) :
    List.ofFn w.val = encodeList T := by
  have hlen := pathCuts_length_eq_zeroLabels_add_one T.degree T.sum_degree_add_one w
  have hstate : ∀ i : ℕ, i ≤ (Compression.zeroLabels T.degree).length →
      ∀ a : ℕ, (pathCuts w.val)[i]? = some a →
        encoderSeenBefore T i = sourceSeenBefore T T.degree w.val i a ∧
          encoderWordPrefix T i = (List.ofFn w.val).take a := by
    intro i
    induction i with
    | zero =>
      intro _ a ha
      have ha0 : a = 0 := Option.some.inj (ha.symm.trans (pathCuts_initial w.val))
      subst a
      constructor
      · rw [sourceSeenBefore_zero]
        simp only [encoderSeenBefore, List.take_zero, List.flatMap_nil, List.toFinset_nil,
          Finset.union_empty]
      · rw [encoderWordPrefix_zero, List.take_zero]
    | succ i ih =>
      intro hib b hb
      have hlt : i < (Compression.zeroLabels T.degree).length := by omega
      have hidx : i + 1 < (pathCuts w.val).length := by rw [hlen]; omega
      obtain ⟨a, b', ha, hb', hab⟩ := pathCuts_adjacent w.val hn i hidx
      have hbeq : b' = b := Option.some.inj (hb'.symm.trans hb)
      subst b'
      obtain ⟨hseen, hword⟩ := ih (by omega) a ha
      let ii : Fin (Compression.zeroLabels T.degree).length := ⟨i, hlt⟩
      have hbn := pathCuts_value_le_terminal w.val (i + 1) b hb
      have hanchor : a = 0 ∨ IsRepeat w.val ⟨a, by omega⟩ := by
        by_cases hi0 : i = 0
        · left
          have hzero : (pathCuts w.val)[0]? = some a := by simpa only [hi0] using ha
          exact Option.some.inj (hzero.symm.trans (pathCuts_initial w.val))
        · right
          have hmem := pathCuts_internal_is_repeat w.val hn i (by omega) hidx
          have hstart : (pathCuts w.val)[i]'(by omega) = a :=
            Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
          rw [hstart] at hmem
          obtain ⟨j, hjrep, hja⟩ := (mem_repeatPositions w.val a).mp hmem
          have hj : j = ⟨a, by omega⟩ := Fin.ext hja
          exact hj ▸ hjrep
      have hnew : ∀ j : Fin (n - 1), a < j.val → j.val < b → ¬ IsRepeat w.val j := by
        intro j haj hjb hjrep
        apply no_repeat_between_pathCuts w.val hn i hidx a b ha hb haj hjb
        exact (mem_repeatPositions w.val j.val).mpr ⟨j, hjrep, rfl⟩
      exact (encoder_source_step T w hn hroot ii a b hab hbn hanchor hnew
        hseen hword (hedges ii a b ha hb)).2
  have hterminal := (hstate (Compression.zeroLabels T.degree).length le_rfl (n - 1)
    (pathCuts_terminal T.degree T.sum_degree_add_one w)).2
  rw [encoderWordPrefix_full] at hterminal
  have htake : (List.ofFn w.val).take (n - 1) = List.ofFn w.val :=
    List.take_of_length_le (by simp only [List.length_ofFn]; exact le_rfl)
  exact (hterminal.trans htake).symm

end CriticalTrees.FoataFuchs
