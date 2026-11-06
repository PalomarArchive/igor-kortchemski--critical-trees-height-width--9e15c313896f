module

public import CriticalTrees.Tree.FoataFuchs.DecodeTree

/-! # The actual attachment targets enumerate every nonroot label once -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem nextLeaf?_index_injective (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (k l : Fin (n - 1)) (v : Fin n)
    (hk : nextLeaf? d w.val k = some v) (hl : nextLeaf? d w.val l = some v) :
    repeatsThrough w.val k = repeatsThrough w.val l := by
  have hik := repeatsThrough_lt_zeroLabels d hd w k
  have hil := repeatsThrough_lt_zeroLabels d hd w l
  rw [nextLeaf?, List.getElem?_eq_getElem hik] at hk
  rw [nextLeaf?, List.getElem?_eq_getElem hil] at hl
  exact (Compression.nodup_zeroLabels d).getElem_inj_iff.mp
    ((Option.some.inj hk).trans (Option.some.inj hl).symm)

theorem stepTarget_eq_some_injective (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (k l : Fin (n - 1)) (v : Fin n)
    (hk : stepTarget d w.val k = some v) (hl : stepTarget d w.val l = some v) : k = l := by
  rcases stepTarget_cases d w.val k v hk with ⟨j, hj, hjnew, hjv⟩ | ⟨hkcut, hkleaf⟩
  · rcases stepTarget_cases d w.val l v hl with ⟨a, ha, hanew, hav⟩ | ⟨_, hlleaf⟩
    · have hja := firstOccurrence_injective w.val j a hjnew hanew (hjv.trans hav.symm)
      apply Fin.ext
      have := congrArg Fin.val hja
      omega
    · have hpos := word_degree_ne_zero d w j
      have hzero := nextLeaf?_degree_zero d w.val l v hlleaf
      exact False.elim (hpos (hjv.symm ▸ hzero))
  · rcases stepTarget_cases d w.val l v hl with ⟨a, _, _, hav⟩ | ⟨hlcut, hlleaf⟩
    · have hpos := word_degree_ne_zero d w a
      have hzero := nextLeaf?_degree_zero d w.val k v hkleaf
      exact False.elim (hpos (hav.symm ▸ hzero))
    · have hcount := nextLeaf?_index_injective d hd w k l v hkleaf hlleaf
      rcases lt_trichotomy k l with hkl | heq | hlk
      · have hlt := repeatsThrough_lt_of_cut w.val k l hkl hkcut
        omega
      · exact heq
      · have hlt := repeatsThrough_lt_of_cut w.val l k hlk hlcut
        omega

/-- The genuine target selected only after totality has been proved. -/
noncomputable def attachment (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (k : Fin (n - 1)) : Fin n :=
  (stepTarget_total d hd w k).choose

theorem stepTarget_attachment (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (k : Fin (n - 1)) :
    stepTarget d w.val k = some (attachment d hd w k) :=
  (stepTarget_total d hd w k).choose_spec

theorem attachment_injective (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) : Function.Injective (attachment d hd w) := by
  intro k l h
  apply stepTarget_eq_some_injective d hd w k l (attachment d hd w l)
  · rw [stepTarget_attachment d hd w k, h]
  · exact stepTarget_attachment d hd w l

theorem stepTarget_ne_first (d : Fin n → ℕ) (w : WordSpace d) (hn : 2 ≤ n)
    (k : Fin (n - 1)) (v : Fin n) (hv : stepTarget d w.val k = some v) :
    v ≠ w.val ⟨0, by omega⟩ := by
  intro heq
  rcases stepTarget_cases d w.val k v hv with ⟨j, hj, hjnew, hjv⟩ | ⟨_, hleaf⟩
  · apply hjnew
    refine ⟨⟨0, by omega⟩, ?_, (hjv.trans heq).symm⟩
    change 0 < j.val
    omega
  · have hzero := nextLeaf?_degree_zero d w.val k v hleaf
    have hpos := word_degree_ne_zero d w ⟨0, by omega⟩
    exact hpos (heq ▸ hzero)

/-- Every nonroot label, including every sorted zero label, is attached once. -/
noncomputable def attachmentEquiv (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) :
    Fin (n - 1) ≃ {v : Fin n // v ≠ w.val ⟨0, by omega⟩} := by
  let f : Fin (n - 1) → {v : Fin n // v ≠ w.val ⟨0, by omega⟩} :=
    fun k => ⟨attachment d hd w k,
      stepTarget_ne_first d w hn k _ (stepTarget_attachment d hd w k)⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  constructor
  · intro k l h
    exact attachment_injective d hd w (congrArg Subtype.val h)
  · rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]

@[simp] theorem attachmentEquiv_val (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    (attachmentEquiv d hd w hn k).val = attachment d hd w k := rfl

end CriticalTrees.FoataFuchs
