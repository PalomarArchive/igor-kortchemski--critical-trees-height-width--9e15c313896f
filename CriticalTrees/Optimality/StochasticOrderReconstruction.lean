module

public import CriticalTrees.Optimality.StochasticOrderForest

/-! # Component anchors and reconstruction after a two-vertex cut -/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

/-- Reattach each missing edge to `i` on `S`, and to `j` otherwise. -/
def rebuiltParent (T : LabeledTree n) (i j : Fin n) (S : Finset (Fin n))
    (v : Fin n) : Fin n :=
  match cutParents T i j v with
  | some p => p
  | none => if v ∈ S then i else j

@[simp] theorem rebuiltParent_root (T : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) : rebuiltParent T i j S T.root = T.root := by
  simp [rebuiltParent]

theorem rebuiltParent_of_not_cut (T : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) {v : Fin n} (hv : v ∉ cutSet T i j) :
    rebuiltParent T i j S v = T.parent v := by
  simp only [mem_cutSet] at hv
  simp [rebuiltParent, cutParents, hv]

theorem rebuiltParent_of_cut (T : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) {v : Fin n} (hv : v ∈ cutSet T i j) :
    rebuiltParent T i j S v = if v ∈ S then i else j := by
  rw [rebuiltParent, (cutParents_eq_none_iff T i j v).mpr hv]

theorem exists_cutBoundary (T : LabeledTree n) (i j v : Fin n) :
    ∃ k : ℕ, T.parent^[k] v = T.root ∨ T.parent^[k] v ∈ cutSet T i j :=
  ⟨T.depth v, Or.inl (T.iterate_depth v)⟩

/-- Distance to the root of the vertex's component in the cut forest. -/
noncomputable def cutDepth (T : LabeledTree n) (i j v : Fin n) : ℕ :=
  Nat.find (exists_cutBoundary T i j v)

/-- The first cut vertex or original root on the original root path. -/
noncomputable def cutAnchor (T : LabeledTree n) (i j v : Fin n) : Fin n :=
  T.parent^[cutDepth T i j v] v

theorem cutAnchor_boundary (T : LabeledTree n) (i j v : Fin n) :
    cutAnchor T i j v = T.root ∨ cutAnchor T i j v ∈ cutSet T i j :=
  Nat.find_spec (exists_cutBoundary T i j v)

theorem cutDepth_le_depth (T : LabeledTree n) (i j v : Fin n) :
    cutDepth T i j v ≤ T.depth v :=
  Nat.find_min' (exists_cutBoundary T i j v) (Or.inl (T.iterate_depth v))

theorem before_cutAnchor (T : LabeledTree n) (i j v : Fin n) {k : ℕ}
    (hk : k < cutDepth T i j v) :
    T.parent^[k] v ≠ T.root ∧ T.parent^[k] v ∉ cutSet T i j := by
  have h := Nat.find_min (exists_cutBoundary T i j v) hk
  exact not_or.mp h

@[simp] theorem cutDepth_root (T : LabeledTree n) (i j : Fin n) :
    cutDepth T i j T.root = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.find_min' (m := 0) (exists_cutBoundary T i j T.root) (Or.inl rfl)

@[simp] theorem cutAnchor_root (T : LabeledTree n) (i j : Fin n) :
    cutAnchor T i j T.root = T.root := by
  simp [cutAnchor]

theorem rebuiltParent_iterate_before (T : LabeledTree n) (i j v : Fin n)
    (S : Finset (Fin n)) {k : ℕ} (hk : k ≤ cutDepth T i j v) :
    (rebuiltParent T i j S)^[k] v = T.parent^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact rebuiltParent_of_not_cut T i j S (before_cutAnchor T i j v (by omega)).2

theorem rebuiltParent_iterate_cutDepth (T : LabeledTree n) (i j v : Fin n)
    (S : Finset (Fin n)) :
    (rebuiltParent T i j S)^[cutDepth T i j v] v = cutAnchor T i j v :=
  rebuiltParent_iterate_before T i j v S le_rfl

/-- The two hubs suffice for connectivity: all other vertices follow their
original root path until its first reattached edge. -/
theorem rebuiltParent_reachesRoot (T : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n))
    (hi : ∃ k, (rebuiltParent T i j S)^[k] i = T.root)
    (hj : ∃ k, (rebuiltParent T i j S)^[k] j = T.root) :
    ∀ v, ∃ k, (rebuiltParent T i j S)^[k] v = T.root := by
  intro v
  induction hdepth : T.depth v using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hv : v = T.root
    · exact ⟨0, hv⟩
    by_cases hc : v ∈ cutSet T i j
    · have hp := rebuiltParent_of_cut T i j S hc
      by_cases hs : v ∈ S
      · obtain ⟨k, hk⟩ := hi
        exact ⟨k + 1, by simpa [Function.iterate_succ_apply, hp, hs] using hk⟩
      · obtain ⟨k, hk⟩ := hj
        exact ⟨k + 1, by simpa [Function.iterate_succ_apply, hp, hs] using hk⟩
    · have hd := T.depth_eq_parent_add_one v hv
      obtain ⟨k, hk⟩ := ih (T.depth (T.parent v)) (by omega) (T.parent v) rfl
      exact ⟨k + 1, by
        simpa only [Function.iterate_succ_apply, rebuiltParent_of_not_cut T i j S hc] using hk⟩

/-- Reconstruct a tree after connectivity has been established. -/
def rebuiltTree (T : LabeledTree n) (i j : Fin n) (S : Finset (Fin n))
    (hi : ∃ k, (rebuiltParent T i j S)^[k] i = T.root)
    (hj : ∃ k, (rebuiltParent T i j S)^[k] j = T.root) : LabeledTree n where
  root := T.root
  parent := rebuiltParent T i j S
  parent_root := rebuiltParent_root T i j S
  reachesRoot := rebuiltParent_reachesRoot T i j S hi hj

theorem cutAnchor_depth_le (T : LabeledTree n) (i j v : Fin n) :
    T.depth (cutAnchor T i j v) ≤ T.depth v := by
  simp only [cutAnchor, LabeledTree.depth_iterate_parent]
  exact Nat.sub_le _ _

theorem cutAnchor_parent_ne (T : LabeledTree n) (i j v : Fin n)
    (hv : cutAnchor T i j v ≠ T.root) :
    T.parent (cutAnchor T i j v) ≠ v := by
  intro hp
  have hd := T.depth_eq_parent_add_one (cutAnchor T i j v) hv
  rw [hp] at hd
  have := cutAnchor_depth_le T i j v
  omega

theorem cutAnchor_first_parent (T : LabeledTree n) (i j : Fin n)
    (hi : cutAnchor T i j i ≠ T.root) :
    T.parent (cutAnchor T i j i) = j ∧ T.depth j < T.depth i := by
  have hc := (cutAnchor_boundary T i j i).resolve_left hi
  have hp := (mem_cutSet T i j _).mp hc
  have hpj := hp.2.resolve_left (cutAnchor_parent_ne T i j i hi)
  refine ⟨hpj, ?_⟩
  have hd := T.depth_eq_parent_add_one _ hp.1
  rw [hpj] at hd
  have := cutAnchor_depth_le T i j i
  omega

theorem cutAnchor_second_parent (T : LabeledTree n) (i j : Fin n)
    (hj : cutAnchor T i j j ≠ T.root) :
    T.parent (cutAnchor T i j j) = i ∧ T.depth i < T.depth j := by
  have hc := (cutAnchor_boundary T i j j).resolve_left hj
  have hp := (mem_cutSet T i j _).mp hc
  have hpi := hp.2.resolve_right (cutAnchor_parent_ne T i j j hj)
  refine ⟨hpi, ?_⟩
  have hd := T.depth_eq_parent_add_one _ hp.1
  rw [hpi] at hd
  have := cutAnchor_depth_le T i j j
  omega

/-- Both attachment vertices cannot lie outside the root component. -/
theorem cutAnchor_hubs_root (T : LabeledTree n) (i j : Fin n) :
    cutAnchor T i j i = T.root ∨ cutAnchor T i j j = T.root := by
  by_contra h
  obtain ⟨hi, hj⟩ := not_or.mp h
  have := (cutAnchor_first_parent T i j hi).2
  have := (cutAnchor_second_parent T i j hj).2
  omega

/-- Depth in any connected reconstruction is the internal component depth
plus the depth assigned to its component root. -/
theorem depth_eq_cutAnchor_add (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    (v : Fin n) :
    U.depth v = U.depth (cutAnchor T i j v) + cutDepth T i j v := by
  have hiter : U.parent^[cutDepth T i j v] v = cutAnchor T i j v := by
    rw [hp]
    exact rebuiltParent_iterate_cutDepth T i j v S
  have hle : cutDepth T i j v ≤ U.depth v := by
    by_contra h
    have hlt : U.depth v < cutDepth T i j v := by omega
    have hb := (before_cutAnchor T i j v hlt).1
    have heq := rebuiltParent_iterate_before T i j v S (Nat.le_of_lt hlt)
    rw [← hp, U.iterate_depth, hr] at heq
    exact hb heq.symm
  have hd := U.depth_iterate_parent v (cutDepth T i j v)
  rw [hiter] at hd
  omega

/-- In a connected reconstruction a component cannot attach back to a vertex
inside itself. -/
theorem rebuiltParent_own_anchor_ne (T : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n))
    (hconn : ∀ w, ∃ k, (rebuiltParent T i j S)^[k] w = T.root)
    (v : Fin n) (hv : cutAnchor T i j v ≠ T.root) :
    rebuiltParent T i j S (cutAnchor T i j v) ≠ v := by
  intro hp
  let U := rebuiltTree T i j S (hconn i) (hconn j)
  have hu : cutAnchor T i j v ≠ U.root := hv
  have hd := U.depth_eq_parent_add_one _ hu
  have hp' : U.parent (cutAnchor T i j v) = v := hp
  rw [hp'] at hd
  have hf := depth_eq_cutAnchor_add T U i j S rfl rfl v
  omega

/-- Join a prescribed initial orbit segment to a root-reaching orbit. -/
theorem iterate_reaches_via {α : Type*} (f : α → α) {x y r : α} {a : ℕ}
    (hxy : f^[a] x = y) (hyr : ∃ b, f^[b] y = r) : ∃ k, f^[k] x = r := by
  obtain ⟨b, hb⟩ := hyr
  exact ⟨b + a, by rw [Function.iterate_add_apply, hxy, hb]⟩

/-- Complete characterization of admissible attachments. If the first hub is
outside the root component, its component must be assigned to the second hub;
if the second is outside, its component must be assigned to the first. -/
theorem rebuiltParent_connected_iff (T : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) :
    (∀ w, ∃ k, (rebuiltParent T i j S)^[k] w = T.root) ↔
      (cutAnchor T i j i = T.root ∨ cutAnchor T i j i ∉ S) ∧
      (cutAnchor T i j j = T.root ∨ cutAnchor T i j j ∈ S) := by
  constructor
  · intro hconn
    constructor
    · by_cases hi : cutAnchor T i j i = T.root
      · exact Or.inl hi
      · right
        intro hs
        have hc := (cutAnchor_boundary T i j i).resolve_left hi
        have hp := rebuiltParent_of_cut T i j S hc
        rw [ite_eq_left hs] at hp
        exact rebuiltParent_own_anchor_ne T i j S hconn i hi hp
    · by_cases hj : cutAnchor T i j j = T.root
      · exact Or.inl hj
      · right
        by_contra hs
        have hc := (cutAnchor_boundary T i j j).resolve_left hj
        have hp := rebuiltParent_of_cut T i j S hc
        rw [ite_eq_right hs] at hp
        exact rebuiltParent_own_anchor_ne T i j S hconn j hj hp
  · rintro ⟨hi, hj⟩
    have hroot (v : Fin n) (hv : cutAnchor T i j v = T.root) :
        ∃ k, (rebuiltParent T i j S)^[k] v = T.root :=
      ⟨cutDepth T i j v, (rebuiltParent_iterate_cutDepth T i j v S).trans hv⟩
    rcases cutAnchor_hubs_root T i j with hir | hjr
    · have hreachi := hroot i hir
      apply rebuiltParent_reachesRoot T i j S hreachi
      rcases hj with hjr | hs
      · exact hroot j hjr
      · by_cases hjr : cutAnchor T i j j = T.root
        · exact hroot j hjr
        · have hc := (cutAnchor_boundary T i j j).resolve_left hjr
          have hp := rebuiltParent_of_cut T i j S hc
          rw [ite_eq_left hs] at hp
          apply iterate_reaches_via (rebuiltParent T i j S)
            (rebuiltParent_iterate_cutDepth T i j j S)
          exact iterate_reaches_via (rebuiltParent T i j S)
            (a := 1) (by simpa using hp) hreachi
    · have hreachj := hroot j hjr
      apply rebuiltParent_reachesRoot T i j S _ hreachj
      rcases hi with hir | hs
      · exact hroot i hir
      · by_cases hir : cutAnchor T i j i = T.root
        · exact hroot i hir
        · have hc := (cutAnchor_boundary T i j i).resolve_left hir
          have hp := rebuiltParent_of_cut T i j S hc
          rw [ite_eq_right hs] at hp
          apply iterate_reaches_via (rebuiltParent T i j S)
            (rebuiltParent_iterate_cutDepth T i j i S)
          exact iterate_reaches_via (rebuiltParent T i j S)
            (a := 1) (by simpa using hp) hreachj

/-- The two Boolean attachment conditions produce the reconstructed tree. -/
def reattach (T : LabeledTree n) (i j : Fin n) (S : Finset (Fin n))
    (hi : cutAnchor T i j i = T.root ∨ cutAnchor T i j i ∉ S)
    (hj : cutAnchor T i j j = T.root ∨ cutAnchor T i j j ∈ S) : LabeledTree n :=
  let hconn := (rebuiltParent_connected_iff T i j S).mpr ⟨hi, hj⟩
  rebuiltTree T i j S (hconn i) (hconn j)

end CriticalTrees.Optimality
