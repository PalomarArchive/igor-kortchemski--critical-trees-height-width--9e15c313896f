module

public import CriticalTrees.Tree.FoataFuchs.EncodeAlignment

/-! # Exact global-repeat pattern of the concrete encoder segments -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- Within a source segment only its initial anchor can repeat; that anchor
does repeat precisely after the first segment. Novelty is global. -/
theorem encodeFunction_segment_repeat (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (r : Fin (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]).length) :
    IsRepeat (encodeFunction T) (segmentWordIndex T i r) ↔
      0 < i.val ∧ r.val = 0 := by
  let seg := encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val]
  obtain ⟨a, ha, hhead, hnodup, _, htailfresh⟩ := encoderSegment_shape T hn i
  have hnotlocal : seg[r.val] ∉ seg.take r.val := by
    intro hmem
    obtain ⟨s, hs, hsv⟩ := List.mem_take_iff_getElem.mp hmem
    have heq : s = r.val := hnodup.getElem_inj_iff.mp hsv
    omega
  rw [isRepeat_iff_mem_take_ofFn, ofFn_encodeFunction,
    encodeList_take_segmentWordIndex, encodeFunction_segmentWordIndex, List.mem_append]
  change (seg[r.val] ∈ encoderWordPrefix T i.val ∨ seg[r.val] ∈ seg.take r.val) ↔ _
  simp only [hnotlocal, or_false]
  by_cases hr0 : r.val = 0
  · obtain ⟨tail, hseg⟩ := List.head?_eq_some_iff.mp hhead
    have hletter : seg[r.val] = a := by
      change (encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val])[r.val] = a
      simp only [hseg, hr0, List.getElem_cons_zero]
    have hpos : T.degree a ≠ 0 := by
      have h := word_degree_ne_zero T.degree (encode (⟨T, rfl⟩ : Compression.DegreeFiber T.degree))
        (segmentWordIndex T i r)
      change T.degree (encodeFunction T (segmentWordIndex T i r)) ≠ 0 at h
      rw [encodeFunction_segmentWordIndex] at h
      change T.degree seg[r.val] ≠ 0 at h
      rwa [hletter] at h
    rw [hletter]
    by_cases hi0 : i.val = 0
    · constructor
      · intro hmem
        have hpzero : encoderWordPrefix T i.val = [] := by
          simp only [hi0, encoderWordPrefix_zero]
        rw [hpzero] at hmem
        exact False.elim (List.not_mem_nil hmem)
      · rintro ⟨hpos, _⟩
        omega
    · have hipos : 0 < i.val := by omega
      have hmem : a ∈ encoderWordPrefix T i.val :=
        (encoderWordPrefix_support T hn i.val hipos (by have := i.isLt; omega) a).mpr ⟨ha, hpos⟩
      exact ⟨fun _ => ⟨hipos, hr0⟩, fun _ => hmem⟩
  · have hrtail : r.val - 1 < seg.tail.length := by
      rw [List.length_tail]
      have := r.isLt
      change r.val < seg.length at this
      omega
    have hmemtail : seg[r.val] ∈ seg.tail := by
      have h := List.getElem_mem hrtail
      rw [List.getElem_tail] at h
      have hpred : r.val - 1 + 1 = r.val := by omega
      simpa only [hpred] using h
    have hnotseen := htailfresh _ hmemtail
    have hnotprefix : seg[r.val] ∉ encoderWordPrefix T i.val := by
      intro hmem
      by_cases hi0 : i.val = 0
      · have hpzero : encoderWordPrefix T i.val = [] := by
          simp only [hi0, encoderWordPrefix_zero]
        rw [hpzero] at hmem
        exact List.not_mem_nil hmem
      · have hseen := (encoderWordPrefix_support T hn i.val (by omega)
          (by have := i.isLt; omega) _).mp hmem
        exact hnotseen hseen.1
    exact ⟨fun h => False.elim (hnotprefix h), fun h => False.elim (hr0 h.2)⟩

end CriticalTrees.FoataFuchs
