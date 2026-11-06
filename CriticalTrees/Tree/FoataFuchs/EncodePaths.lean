module

public import CriticalTrees.Tree.FoataFuchs.Encode

/-! # Actual root paths and ancestor-closed explored vertices -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

@[simp] theorem length_rootPath (T : LabeledTree n) (v : Fin n) :
    (rootPath T v).length = T.depth v + 1 := by
  simp only [rootPath, List.length_reverse, List.length_ofFn]

theorem rootPath_ne_nil (T : LabeledTree n) (v : Fin n) : rootPath T v ≠ [] := by
  intro h
  have hlen := length_rootPath T v
  rw [h, List.length_nil] at hlen
  omega

@[simp] theorem rootPath_root (T : LabeledTree n) : rootPath T T.root = [T.root] := by
  simp [rootPath]

theorem rootPath_eq_parent_append (T : LabeledTree n) (v : Fin n) (hv : v ≠ T.root) :
    rootPath T v = rootPath T (T.parent v) ++ [v] := by
  rw [rootPath, T.depth_eq_parent_add_one v hv, List.ofFn_succ, List.reverse_cons]
  simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
    Function.iterate_succ_apply]
  rfl

@[simp] theorem head?_rootPath (T : LabeledTree n) (v : Fin n) :
    (rootPath T v).head? = some T.root := by
  induction v using (measure T.depth).wf.induction with
  | h v ih =>
    by_cases hv : v = T.root
    · subst v
      simp
    · have hlt : T.depth (T.parent v) < T.depth v := by
        have := T.depth_eq_parent_add_one v hv
        omega
      rw [rootPath_eq_parent_append T v hv, List.head?_append_of_ne_nil _ (rootPath_ne_nil T _)]
      exact ih _ hlt

@[simp] theorem getLast?_rootPath (T : LabeledTree n) (v : Fin n) :
    (rootPath T v).getLast? = some v := by
  by_cases hv : v = T.root
  · subst v
    simp
  · rw [rootPath_eq_parent_append T v hv]
    simp

theorem mem_rootPath_iff (T : LabeledTree n) (v u : Fin n) :
    u ∈ rootPath T v ↔ ∃ k : ℕ, k ≤ T.depth v ∧ T.parent^[k] v = u := by
  simp only [rootPath, List.mem_reverse, List.mem_ofFn]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k.val, by have := k.isLt; omega, hk⟩
  · rintro ⟨k, hk, hu⟩
    exact ⟨⟨k, by omega⟩, hu⟩

@[simp] theorem root_mem_rootPath (T : LabeledTree n) (v : Fin n) :
    T.root ∈ rootPath T v :=
  (mem_rootPath_iff T v T.root).mpr ⟨T.depth v, le_rfl, T.iterate_depth v⟩

@[simp] theorem self_mem_rootPath (T : LabeledTree n) (v : Fin n) : v ∈ rootPath T v :=
  (mem_rootPath_iff T v v).mpr ⟨0, Nat.zero_le _, rfl⟩

theorem parent_mem_rootPath (T : LabeledTree n) (v u : Fin n)
    (hu : u ∈ rootPath T v) : T.parent u ∈ rootPath T v := by
  obtain ⟨k, hk, hku⟩ := (mem_rootPath_iff T v u).mp hu
  by_cases hlt : k < T.depth v
  · apply (mem_rootPath_iff T v _).mpr
    refine ⟨k + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', hku]
  · have heq : k = T.depth v := by omega
    have hur : u = T.root := by
      rw [← hku, heq]
      exact T.iterate_depth v
    rw [hur, T.parent_root]
    exact root_mem_rootPath T v

theorem root_mem_encoderSeenBefore (T : LabeledTree n) (i : ℕ) :
    T.root ∈ encoderSeenBefore T i := by
  simp [encoderSeenBefore]

/-- The explored set used by the concrete encoder is genuinely ancestor-closed. -/
theorem parent_mem_encoderSeenBefore (T : LabeledTree n) (i : ℕ) (u : Fin n)
    (hu : u ∈ encoderSeenBefore T i) : T.parent u ∈ encoderSeenBefore T i := by
  simp only [encoderSeenBefore, Finset.mem_union, Finset.mem_singleton,
    List.mem_toFinset, List.mem_flatMap] at hu ⊢
  rcases hu with hroot | ⟨leaf, hleaf, hpath⟩
  · left
    rw [hroot, T.parent_root]
  · right
    exact ⟨leaf, hleaf, parent_mem_rootPath T leaf u hpath⟩

theorem iterate_mem_encoderSeenBefore (T : LabeledTree n) (i : ℕ) (u : Fin n)
    (hu : u ∈ encoderSeenBefore T i) (k : ℕ) : T.parent^[k] u ∈ encoderSeenBefore T i := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact parent_mem_encoderSeenBefore T i _ ih

end CriticalTrees.FoataFuchs
