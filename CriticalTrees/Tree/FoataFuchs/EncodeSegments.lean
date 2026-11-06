module

public import CriticalTrees.Tree.FoataFuchs.EncodeInverse

/-! # Explored vertices and nonempty segments of the actual source encoder -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem root_degree_ne_zero (T : LabeledTree n) (hn : 2 ≤ n) : T.degree T.root ≠ 0 := by
  intro hz
  have hall : ∀ v : Fin n, v = T.root := fun v =>
    (zero_degree_mem_rootPath T T.root v hz (root_mem_rootPath T v)).symm
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have h := congrArg Fin.val ((hall a).trans (hall b).symm)
  change 0 = 1 at h
  omega

theorem zero_leaf_ne_root (T : LabeledTree n) (hn : 2 ≤ n) (leaf : Fin n)
    (hleaf : T.degree leaf = 0) : leaf ≠ T.root := by
  intro h
  exact root_degree_ne_zero T hn (h ▸ hleaf)

theorem freshVertices_ne_nil (T : LabeledTree n) (hn : 2 ≤ n)
    (i : Fin (Compression.zeroLabels T.degree).length) : freshVertices T i ≠ [] := by
  have hleaf : T.degree (Compression.zeroLabels T.degree)[i.val] = 0 :=
    (Compression.mem_zeroLabels _ _).mp (List.getElem_mem i.isLt)
  have hmem := leaf_mem_freshVertices T i (zero_leaf_ne_root T hn _ hleaf)
  intro hnil
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-- The discoveries before a leaf-index boundary, with their actual order retained. -/
noncomputable def freshPrefix (T : LabeledTree n) (i : ℕ) : List (Fin n) :=
  ((List.ofFn (freshVertices T)).take i).flatten

@[simp] theorem freshPrefix_zero (T : LabeledTree n) : freshPrefix T 0 = [] := by
  simp [freshPrefix]

theorem freshPrefix_succ (T : LabeledTree n) (i : ℕ)
    (hi : i < (Compression.zeroLabels T.degree).length) :
    freshPrefix T (i + 1) = freshPrefix T i ++ freshVertices T ⟨i, hi⟩ := by
  unfold freshPrefix
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.flatten_append]
  simp only [List.getElem_ofFn, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem encoderSeenBefore_succ (T : LabeledTree n) (i : ℕ)
    (hi : i < (Compression.zeroLabels T.degree).length) :
    encoderSeenBefore T (i + 1) = encoderSeenBefore T i ∪
      (rootPath T (Compression.zeroLabels T.degree)[i]).toFinset := by
  simp only [encoderSeenBefore, List.take_succ_eq_append_getElem hi,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.toFinset_append, Finset.union_assoc]

/-- The concrete explored set is precisely the root and all prior discoveries. -/
theorem encoderSeenBefore_eq_freshPrefix (T : LabeledTree n) (i : ℕ)
    (hi : i ≤ (Compression.zeroLabels T.degree).length) :
    encoderSeenBefore T i = {T.root} ∪ (freshPrefix T i).toFinset := by
  induction i with
  | zero => simp [encoderSeenBefore]
  | succ i ih =>
    have hlt : i < (Compression.zeroLabels T.degree).length := by omega
    have hprev := ih (by omega)
    rw [encoderSeenBefore_succ T i hlt, freshPrefix_succ T i hlt]
    ext v
    simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
      List.mem_append, mem_freshVertices]
    have hmem : v ∈ encoderSeenBefore T i ↔ v = T.root ∨ v ∈ freshPrefix T i := by
      rw [hprev]
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
    tauto

/-- The source word produced before the `i`-th leaf visit. -/
noncomputable def encoderWordPrefix (T : LabeledTree n) (i : ℕ) : List (Fin n) :=
  (freshPrefix T i).map T.parent

@[simp] theorem encoderWordPrefix_zero (T : LabeledTree n) : encoderWordPrefix T 0 = [] := by
  simp [encoderWordPrefix]

theorem encoderWordPrefix_succ (T : LabeledTree n) (i : ℕ)
    (hi : i < (Compression.zeroLabels T.degree).length) :
    encoderWordPrefix T (i + 1) = encoderWordPrefix T i ++
      encodeSegment T i (Compression.zeroLabels T.degree)[i] := by
  rw [encoderWordPrefix, freshPrefix_succ T i hi, List.map_append]
  rfl

theorem encoderWordPrefix_full (T : LabeledTree n) :
    encoderWordPrefix T (Compression.zeroLabels T.degree).length = encodeList T := by
  rw [encoderWordPrefix, freshPrefix]
  rw [List.take_of_length_le (by simp)]
  exact (encodeList_eq_map_freshEnumeration T).symm

end CriticalTrees.FoataFuchs
