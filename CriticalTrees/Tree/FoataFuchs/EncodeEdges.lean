module

public import CriticalTrees.Tree.FoataFuchs.EncodePaths

/-! # Edges and leaves on actual root paths -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

private theorem zip_append_single_tail {α : Type} (p : List α) (hp : p ≠ [])
    (x : α) :
    List.zip (p ++ [x]) (p ++ [x]).tail =
      List.zip p p.tail ++ [(p.getLast hp, x)] := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons]
      congr 1
      exact ih (by simp)

/-- Every consecutive pair in a root path is an actual parent edge. -/
theorem rootPath_edge (T : LabeledTree n) (leaf u v : Fin n)
    (h : (u, v) ∈ (rootPath T leaf).zip (rootPath T leaf).tail) :
    v ≠ T.root ∧ T.parent v = u := by
  induction leaf using (measure T.depth).wf.induction generalizing u v with
  | h leaf ih =>
    by_cases hroot : leaf = T.root
    · subst leaf
      simp at h
    · have hlt : T.depth (T.parent leaf) < T.depth leaf := by
        have := T.depth_eq_parent_add_one leaf hroot
        omega
      rw [rootPath_eq_parent_append T leaf hroot] at h
      have hpne := rootPath_ne_nil T (T.parent leaf)
      have hzip := zip_append_single_tail (rootPath T (T.parent leaf)) hpne leaf
      rw [hzip] at h
      have hlast : (rootPath T (T.parent leaf)).getLast hpne = T.parent leaf := by
        have h := getLast?_rootPath T (T.parent leaf)
        rw [List.getLast?_eq_getLast_of_ne_nil hpne] at h
        exact Option.some.inj h
      rw [hlast] at h
      rcases List.mem_append.mp h with hold | hlast
      · exact ih (T.parent leaf) hlt u v hold
      · have heq := List.mem_singleton.mp hlast
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hroot, rfl⟩

/-- A root path contains no vertex twice. -/
theorem rootPath_nodup (T : LabeledTree n) (v : Fin n) :
    (rootPath T v).Nodup := by
  rw [rootPath]
  apply List.nodup_reverse.mpr
  exact List.nodup_ofFn_ofInjective (T.injective_parent_chain v)

private theorem exists_child_of_degree_pos (T : LabeledTree n) (v : Fin n)
    (hv : 0 < T.degree v) :
    ∃ w : Fin n, w ≠ T.root ∧ T.parent w = v := by
  have hcard : 0 < (Finset.univ.filter (fun w : Fin n =>
      w ≠ T.root ∧ T.parent w = v)).card := by
    simpa [LabeledTree.degree] using hv
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  exact ⟨w, (Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2⟩

/-- Every vertex lies on the root path to some zero-degree leaf. -/
theorem exists_zero_degree_leaf_rootPath (T : LabeledTree n) (v : Fin n) :
    ∃ leaf : Fin n, T.degree leaf = 0 ∧ v ∈ rootPath T leaf := by
  induction v using (measure (fun v : Fin n => n - T.depth v)).wf.induction with
  | h v ih =>
    by_cases hzero : T.degree v = 0
    · exact ⟨v, hzero, self_mem_rootPath T v⟩
    · have hpos : 0 < T.degree v := Nat.pos_of_ne_zero hzero
      obtain ⟨w, hwroot, hwparent⟩ := exists_child_of_degree_pos T v hpos
      have hdepth : T.depth w = T.depth v + 1 := by
        have h := T.depth_eq_parent_add_one w hwroot
        rw [hwparent] at h
        exact h
      have hlt : n - T.depth w < n - T.depth v := by
        have := T.depth_lt_size v
        omega
      obtain ⟨leaf, hleaf, hwpath⟩ := ih w hlt
      refine ⟨leaf, hleaf, ?_⟩
      rw [← hwparent]
      exact parent_mem_rootPath T leaf w hwpath

end CriticalTrees.FoataFuchs
