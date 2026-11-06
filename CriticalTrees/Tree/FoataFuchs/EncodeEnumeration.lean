module

public import CriticalTrees.Tree.FoataFuchs.EncodeEdges
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Finset.Max

/-! # Each nonroot vertex is discovered exactly once by the source encoder -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

noncomputable def freshVertices (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length) : List (Fin n) :=
  (rootPath T (Compression.zeroLabels T.degree)[i.val]).filter
    (fun v => decide (v ∉ encoderSeenBefore T i.val))

noncomputable def freshEnumeration (T : LabeledTree n) : List (Fin n) :=
  (List.ofFn (freshVertices T)).flatten

theorem mem_freshVertices (T : LabeledTree n)
    (i : Fin (Compression.zeroLabels T.degree).length) (v : Fin n) :
    v ∈ freshVertices T i ↔
      v ∈ rootPath T (Compression.zeroLabels T.degree)[i.val] ∧
        v ∉ encoderSeenBefore T i.val := by
  simp [freshVertices]

theorem mem_seen_of_earlier_path (T : LabeledTree n)
    (i j : Fin (Compression.zeroLabels T.degree).length) (hij : i < j)
    (v : Fin n) (hv : v ∈ rootPath T (Compression.zeroLabels T.degree)[i.val]) :
    v ∈ encoderSeenBefore T j.val := by
  simp only [encoderSeenBefore, Finset.mem_union, Finset.mem_singleton,
    List.mem_toFinset, List.mem_flatMap]
  right
  refine ⟨(Compression.zeroLabels T.degree)[i.val], ?_, hv⟩
  apply List.mem_take_iff_getElem.mpr
  exact ⟨i.val, by have := i.isLt; omega, rfl⟩

theorem freshEnumeration_nodup (T : LabeledTree n) : (freshEnumeration T).Nodup := by
  unfold freshEnumeration
  apply List.nodup_flatten.mpr
  constructor
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact (rootPath_nodup T _).filter _
  · rw [List.pairwise_ofFn]
    intro i j hij
    apply List.disjoint_left.mpr
    intro v hvi hvj
    have hi := (mem_freshVertices T i v).mp hvi
    have hj := (mem_freshVertices T j v).mp hvj
    exact hj.2 (mem_seen_of_earlier_path T i j hij v hi.1)

theorem exists_mem_freshVertices (T : LabeledTree n) (v : Fin n) (hv : v ≠ T.root) :
    ∃ i : Fin (Compression.zeroLabels T.degree).length, v ∈ freshVertices T i := by
  classical
  obtain ⟨leaf, hleaf, hvpath⟩ := exists_zero_degree_leaf_rootPath T v
  obtain ⟨j, hj, hjleaf⟩ := List.getElem_of_mem
    ((Compression.mem_zeroLabels T.degree leaf).mpr hleaf)
  let A : Finset (Fin (Compression.zeroLabels T.degree).length) :=
    Finset.univ.filter (fun i => v ∈ rootPath T (Compression.zeroLabels T.degree)[i.val])
  have hA : A.Nonempty := ⟨⟨j, hj⟩, by simp [A, hjleaf, hvpath]⟩
  let i := A.min' hA
  have hi : i ∈ A := A.min'_mem hA
  have hvi : v ∈ rootPath T (Compression.zeroLabels T.degree)[i.val] :=
    (Finset.mem_filter.mp hi).2
  refine ⟨i, (mem_freshVertices T i v).mpr ⟨hvi, ?_⟩⟩
  intro hseen
  simp only [encoderSeenBefore, Finset.mem_union, Finset.mem_singleton,
    List.mem_toFinset, List.mem_flatMap] at hseen
  rcases hseen with hr | ⟨u, hu, hvu⟩
  · exact hv hr
  · obtain ⟨k, hk, hku⟩ := List.mem_take_iff_getElem.mp hu
    let k' : Fin (Compression.zeroLabels T.degree).length := ⟨k, by omega⟩
    have hkA : k' ∈ A := by simp [A, k', hku, hvu]
    have hmin := A.min'_le k' hkA
    change i ≤ k' at hmin
    have hval : i.val ≤ k := hmin
    omega

theorem mem_freshEnumeration (T : LabeledTree n) (v : Fin n) :
    v ∈ freshEnumeration T ↔ v ≠ T.root := by
  constructor
  · intro h
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    intro hv
    exact ((mem_freshVertices T i v).mp hvl).2 (hv ▸ root_mem_encoderSeenBefore T i.val)
  · intro hv
    obtain ⟨i, hi⟩ := exists_mem_freshVertices T v hv
    exact List.mem_flatten.mpr ⟨freshVertices T i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

theorem freshEnumeration_toFinset (T : LabeledTree n) :
    (freshEnumeration T).toFinset = Finset.univ.erase T.root := by
  ext v
  simp [mem_freshEnumeration]

theorem length_freshEnumeration (T : LabeledTree n) :
    (freshEnumeration T).length = n - 1 := by
  rw [← List.toFinset_card_of_nodup (freshEnumeration_nodup T), freshEnumeration_toFinset]
  simp

theorem encodeList_eq_map_freshEnumeration (T : LabeledTree n) :
    encodeList T = (freshEnumeration T).map T.parent := by
  have hzip : List.ofFn (fun i : Fin (Compression.zeroLabels T.degree).length =>
      ((Compression.zeroLabels T.degree)[i.val], i.val)) =
        (Compression.zeroLabels T.degree).zipIdx := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  rw [encodeList, ← hzip, List.map_ofFn, freshEnumeration, List.map_flatten, List.map_ofFn]
  rfl

theorem length_encodeList (T : LabeledTree n) : (encodeList T).length = n - 1 := by
  rw [encodeList_eq_map_freshEnumeration, List.length_map, length_freshEnumeration]

theorem count_encodeList (T : LabeledTree n) (v : Fin n) :
    (encodeList T).count v = T.degree v := by
  rw [encodeList_eq_map_freshEnumeration, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((freshEnumeration_nodup T).filter _),
    List.toFinset_filter, freshEnumeration_toFinset]
  unfold LabeledTree.degree
  congr 1
  ext u
  simp

end CriticalTrees.FoataFuchs
