module

public import CriticalTrees.Tree.FoataFuchs.EncodeSegments

/-! # Positive explored vertices are exactly the previous encoder letters -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem degree_parent_ne_zero (T : LabeledTree n) (v : Fin n) (hv : v ≠ T.root) :
    T.degree (T.parent v) ≠ 0 := by
  unfold LabeledTree.degree
  exact ne_of_gt (Finset.card_pos.mpr ⟨v, by simp [hv]⟩)

/-- A source segment records its explored anchor and each fresh nonleaf.
The terminal fresh leaf is precisely the one omitted label. -/
theorem encodeSegment_support (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length) :
    ∃ a : Fin n, a ∈ encoderSeenBefore T i.val ∧ T.degree a ≠ 0 ∧
      ∀ u : Fin n,
        u ∈ encodeSegment T i.val (Compression.zeroLabels T.degree)[i.val] ↔
          u = a ∨ (u ∈ freshVertices T i ∧ T.degree u ≠ 0) := by
  let leaf := (Compression.zeroLabels T.degree)[i.val]
  let S := encoderSeenBefore T i.val
  have hl0 : T.degree leaf = 0 :=
    (Compression.mem_zeroLabels _ _).mp (List.getElem_mem i.isLt)
  have hlfresh := leaf_mem_freshVertices T i (zero_leaf_ne_root T hn leaf hl0)
  have hlnot : leaf ∉ S := ((mem_freshVertices T i leaf).mp hlfresh).2
  obtain ⟨a, Q, R, _, ha, hQ, hfilter, hparents⟩ :=
    rootPath_fresh_suffix T S (root_mem_encoderSeenBefore T i.val)
      (parent_mem_encoderSeenBefore T i.val) leaf
  have hQeq : freshVertices T i = Q := hfilter
  have hseg : encodeSegment T i.val leaf = Q.map T.parent := by
    change (freshVertices T i).map T.parent = Q.map T.parent
    rw [hQeq]
  have hane : a ≠ leaf := fun h => hlnot (h ▸ ha)
  have hamem : a ∈ Q.map T.parent := by
    have h : a ∈ Q.map T.parent ++ [leaf] := by rw [hparents]; simp
    rcases List.mem_append.mp h with h | h
    · exact h
    · exact False.elim (hane (List.mem_singleton.mp h))
  have hpositive : ∀ u ∈ Q.map T.parent, T.degree u ≠ 0 := by
    intro u hu
    obtain ⟨v, hv, hvu⟩ := List.mem_map.mp hu
    have hvr : v ≠ T.root := by
      intro h
      exact hQ v hv (h.symm ▸ root_mem_encoderSeenBefore T i.val)
    exact hvu ▸ degree_parent_ne_zero T v hvr
  refine ⟨a, ha, hpositive a hamem, ?_⟩
  intro u
  rw [hseg, hQeq]
  constructor
  · intro hu
    have hall : u ∈ a :: Q := by rw [← hparents]; exact List.mem_append_left _ hu
    rcases List.mem_cons.mp hall with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hpositive u hu⟩
  · rintro (rfl | ⟨hu, hpos⟩)
    · exact hamem
    · have hall : u ∈ Q.map T.parent ++ [leaf] := by
        rw [hparents]
        exact List.mem_cons_of_mem _ hu
      rcases List.mem_append.mp hall with h | h
      · exact h
      · have heq : u = leaf := List.mem_singleton.mp h
        exact False.elim (hpos (heq.symm ▸ hl0))

/-- After at least one complete leaf visit, prior word support equals exactly
the positive-degree part of the genuine explored set. -/
theorem encoderWordPrefix_support (T : LabeledTree n) (hn : 2 ≤ n)
    (i : ℕ) (hi : 0 < i) (hib : i ≤ (Compression.zeroLabels T.degree).length)
    (u : Fin n) :
    u ∈ encoderWordPrefix T i ↔ u ∈ encoderSeenBefore T i ∧ T.degree u ≠ 0 := by
  revert hi hib
  induction i with
  | zero => intro hi; omega
  | succ i ih =>
    intro hi hib
    have hlt : i < (Compression.zeroLabels T.degree).length := by omega
    let j : Fin (Compression.zeroLabels T.degree).length := ⟨i, hlt⟩
    obtain ⟨a, ha, hapos, hsegment⟩ := encodeSegment_support T hn j
    change a ∈ encoderSeenBefore T i at ha
    have hseen : u ∈ encoderSeenBefore T (i + 1) ↔
        u ∈ encoderSeenBefore T i ∨ u ∈ freshVertices T j := by
      rw [encoderSeenBefore_succ T i hlt]
      simp only [Finset.mem_union, List.mem_toFinset, mem_freshVertices]
      constructor
      · rintro (hs | hp)
        · exact Or.inl hs
        · by_cases hs : u ∈ encoderSeenBefore T i
          · exact Or.inl hs
          · exact Or.inr ⟨hp, hs⟩
      · rintro (hs | ⟨hp, _⟩)
        · exact Or.inl hs
        · exact Or.inr hp
    rw [encoderWordPrefix_succ T i hlt, List.mem_append, hsegment u, hseen]
    by_cases hi0 : i = 0
    · subst i
      have haroot : a = T.root := by simpa [encoderSeenBefore] using ha
      simp only [encoderWordPrefix_zero, List.not_mem_nil, false_or]
      have hrootpos := root_degree_ne_zero T hn
      have hseen0 : u ∈ encoderSeenBefore T 0 ↔ u = T.root := by simp [encoderSeenBefore]
      rw [haroot, hseen0]
      have hupos : u = T.root → T.degree u ≠ 0 := fun h => h.symm ▸ hrootpos
      constructor
      · rintro (hroot | ⟨hfresh, hpos⟩)
        · exact ⟨Or.inl hroot, hupos hroot⟩
        · exact ⟨Or.inr hfresh, hpos⟩
      · rintro ⟨hseen, hpos⟩
        rcases hseen with hroot | hfresh
        · exact Or.inl hroot
        · exact Or.inr ⟨hfresh, hpos⟩
    · have hprev := ih (by omega) (by omega)
      rw [hprev]
      have haposseen : a ∈ encoderSeenBefore T i ∧ T.degree a ≠ 0 := ⟨ha, hapos⟩
      have hua : u = a → u ∈ encoderSeenBefore T i ∧ T.degree u ≠ 0 :=
        fun h => h.symm ▸ haposseen
      constructor
      · rintro (hprev | (heq | hfresh))
        · exact ⟨Or.inl hprev.1, hprev.2⟩
        · have hau := hua heq
          exact ⟨Or.inl hau.1, hau.2⟩
        · exact ⟨Or.inr hfresh.1, hfresh.2⟩
      · rintro ⟨hseen, hpos⟩
        rcases hseen with hseen | hfresh
        · exact Or.inl ⟨hseen, hpos⟩
        · exact Or.inr (Or.inr ⟨hfresh, hpos⟩)

end CriticalTrees.FoataFuchs
