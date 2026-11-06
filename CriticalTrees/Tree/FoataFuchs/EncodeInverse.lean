module

public import CriticalTrees.Tree.FoataFuchs.EncodeConstruction

/-! # Actual child occurrences aligned with the source encoder word -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- The actual newly discovered child corresponding to a source encoder letter. -/
noncomputable def encodedAttachment (T : LabeledTree n) (k : Fin (n - 1)) : Fin n :=
  (freshEnumeration T)[k.val]'(by rw [length_freshEnumeration]; exact k.isLt)

theorem encodedAttachment_ne_root (T : LabeledTree n) (k : Fin (n - 1)) :
    encodedAttachment T k ≠ T.root := by
  apply (mem_freshEnumeration T _).mp
  exact List.getElem_mem _

theorem encodedAttachment_parent (T : LabeledTree n) (k : Fin (n - 1)) :
    T.parent (encodedAttachment T k) = encodeFunction T k := by
  unfold encodeFunction encodedAttachment
  simp only [encodeList_eq_map_freshEnumeration, List.getElem_map]

theorem encodedAttachment_injective (T : LabeledTree n) :
    Function.Injective (encodedAttachment T) := by
  intro k l h
  apply Fin.ext
  exact (freshEnumeration_nodup T).getElem_inj_iff.mp h

/-- The source encoder's actual discoveries enumerate every nonroot label once. -/
noncomputable def encodedAttachmentEquiv (T : LabeledTree n) :
    Fin (n - 1) ≃ {v : Fin n // v ≠ T.root} := by
  let f : Fin (n - 1) → {v : Fin n // v ≠ T.root} :=
    fun k => ⟨encodedAttachment T k, encodedAttachment_ne_root T k⟩
  apply Equiv.ofBijective f
  constructor
  · intro k l h
    exact encodedAttachment_injective T (congrArg Subtype.val h)
  · intro v
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem ((mem_freshEnumeration T v.val).mpr v.property)
    have hin : i < n - 1 := by rwa [length_freshEnumeration] at hi
    exact ⟨⟨i, hin⟩, Subtype.ext hiv⟩

@[simp] theorem encodedAttachmentEquiv_val (T : LabeledTree n) (k : Fin (n - 1)) :
    (encodedAttachmentEquiv T k).val = encodedAttachment T k := rfl

/-- Every encoded letter is the actual parent of its aligned distinct child. -/
theorem encode_parent_at {d : Fin n → ℕ} (T : Compression.DegreeFiber d)
    (k : Fin (n - 1)) :
    T.val.parent (encodedAttachment T.val k) = (encode T).val k :=
  encodedAttachment_parent T.val k

/-- A zero-degree vertex can occur on a root path only as its terminal vertex. -/
theorem zero_degree_mem_rootPath (T : LabeledTree n) (u v : Fin n)
    (hu0 : T.degree u = 0) (hu : u ∈ rootPath T v) : u = v := by
  revert hu
  induction v using (measure T.depth).wf.induction with
  | h v ih =>
    intro hu
    by_cases hv : v = T.root
    · subst v
      simpa only [rootPath_root, List.mem_singleton] using hu
    · have hlt : T.depth (T.parent v) < T.depth v := by
        have := T.depth_eq_parent_add_one v hv
        omega
      rw [rootPath_eq_parent_append T v hv] at hu
      rcases List.mem_append.mp hu with hu | hu
      · have heq := ih (T.parent v) hlt hu
        have hpos : 0 < T.degree (T.parent v) := by
          unfold LabeledTree.degree
          exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩
        rw [heq] at hu0
        omega
      · exact List.mem_singleton.mp hu

/-- A sorted leaf has not occurred on any earlier leaf path.
Only the singleton root leaf is already present initially. -/
theorem leaf_mem_freshVertices (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length)
    (hr : (Compression.zeroLabels T.degree)[i.val] ≠ T.root) :
    (Compression.zeroLabels T.degree)[i.val] ∈ freshVertices T i := by
  apply (mem_freshVertices T i _).mpr
  refine ⟨self_mem_rootPath T _, ?_⟩
  intro hseen
  simp only [encoderSeenBefore, Finset.mem_union, Finset.mem_singleton,
    List.mem_toFinset, List.mem_flatMap] at hseen
  rcases hseen with hroot | ⟨u, hu, hpath⟩
  · exact hr hroot
  · have hzero : T.degree (Compression.zeroLabels T.degree)[i.val] = 0 :=
      (Compression.mem_zeroLabels _ _).mp (List.getElem_mem i.isLt)
    have heq := zero_degree_mem_rootPath T _ u hzero hpath
    obtain ⟨j, hj, hju⟩ := List.mem_take_iff_getElem.mp hu
    have hindex : j = i.val := (Compression.nodup_zeroLabels T.degree).getElem_inj_iff.mp
      (hju.trans heq.symm)
    omega

end CriticalTrees.FoataFuchs
