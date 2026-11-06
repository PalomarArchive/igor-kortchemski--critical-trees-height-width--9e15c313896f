module

public import CriticalTrees.Tree.FoataFuchs.EncodePaths

/-! # The encoder really follows the path from its explored ancestor set -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- For an ancestor-closed set containing the root, the fresh vertices of a
root path form exactly the suffix after its deepest explored ancestor. -/
theorem rootPath_fresh_suffix (T : LabeledTree n) (S : Finset (Fin n))
    (hroot : T.root ∈ S) (hclosed : ∀ u ∈ S, T.parent u ∈ S) (v : Fin n) :
    ∃ (a : Fin n) (Q R : List (Fin n)),
      rootPath T v = R ++ (a :: Q) ∧ a ∈ S ∧ (∀ u ∈ Q, u ∉ S) ∧
      (rootPath T v).filter (fun u => decide (u ∉ S)) = Q ∧
      Q.map T.parent ++ [v] = a :: Q := by
  induction v using (measure T.depth).wf.induction with
  | h v ih =>
    by_cases hvroot : v = T.root
    · subst v
      exact ⟨T.root, [], [], by simp [hroot]⟩
    · have hlt : T.depth (T.parent v) < T.depth v := by
        have := T.depth_eq_parent_add_one v hvroot
        omega
      by_cases hv : v ∈ S
      · have hiter : ∀ k : ℕ, T.parent^[k] v ∈ S := by
          intro k
          induction k with
          | zero => exact hv
          | succ k ihk =>
            rw [Function.iterate_succ_apply']
            exact hclosed _ ihk
        have hall : ∀ u ∈ rootPath T v, u ∈ S := by
          intro u hu
          obtain ⟨k, _, rfl⟩ := (mem_rootPath_iff T v u).mp hu
          exact hiter k
        refine ⟨v, [], rootPath T (T.parent v), ?_, hv, ?_, ?_, ?_⟩
        · exact rootPath_eq_parent_append T v hvroot
        · simp
        · apply List.filter_eq_nil_iff.mpr
          intro u hu
          simp [hall u hu]
        · simp
      · obtain ⟨a, Q, R, hpath, ha, hQ, hfilter, hparents⟩ := ih _ hlt
        refine ⟨a, Q ++ [v], R, ?_, ha, ?_, ?_, ?_⟩
        · rw [rootPath_eq_parent_append T v hvroot, hpath]
          simp only [List.append_assoc, List.cons_append]
        · intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact hQ u hu
          · have huv : u = v := List.mem_singleton.mp hu
            simpa only [huv] using hv
        · rw [rootPath_eq_parent_append T v hvroot, List.filter_append, hfilter]
          simp [hv]
        · rw [List.map_append, List.map_singleton, hparents]
          rfl

/-- The exact source path starts at the deepest previously explored ancestor,
and every vertex after that point is new. -/
theorem encoderPath?_source_suffix (T : LabeledTree n) (_hn : 2 ≤ n)
    (i : ℕ) (leaf : Fin n)
    (hleaf : (Compression.zeroLabels T.degree)[i]? = some leaf) :
    ∃ (a : Fin n) (Q R : List (Fin n)),
      encoderPath? T i = some (a :: Q) ∧ a ∈ encoderSeenBefore T i ∧
      (∀ v ∈ Q, v ∉ encoderSeenBefore T i) ∧
      (a :: Q).getLast? = some leaf ∧ rootPath T leaf = R ++ (a :: Q) := by
  obtain ⟨a, Q, R, hpath, ha, hQ, hfilter, hparents⟩ :=
    rootPath_fresh_suffix T (encoderSeenBefore T i) (root_mem_encoderSeenBefore T i)
      (parent_mem_encoderSeenBefore T i) leaf
  refine ⟨a, Q, R, ?_, ha, hQ, ?_, hpath⟩
  · simp only [encoderPath?, hleaf, Option.map_some, encodeSegment, hfilter, hparents]
  · rw [← hparents]
    simp

end CriticalTrees.FoataFuchs
