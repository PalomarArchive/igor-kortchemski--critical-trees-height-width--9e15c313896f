module

public import CriticalTrees.Optimality.StochasticOrderDefs

/-! # Cutting the children of two labelled vertices

The artificial root self-edge is retained. A missing parent marks a cut child
edge. This is only a partial parent map, not yet a bundled forest equivalence.
-/

@[expose] public section

namespace CriticalTrees.Optimality

/-- Remove precisely the actual child edges leaving `i` and `j`. -/
def cutParents {n : ℕ} (T : LabeledTree n) (i j v : Fin n) : Option (Fin n) :=
  if v ≠ T.root ∧ (T.parent v = i ∨ T.parent v = j) then none else some (T.parent v)

/-- The children assigned to the first of the two attachment vertices. -/
def firstChildren {n : ℕ} (T : LabeledTree n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ≠ T.root ∧ T.parent v = i)

/-- Roots of the components separated from the original root by the cut. -/
def cutSet {n : ℕ} (T : LabeledTree n) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ≠ T.root ∧ (T.parent v = i ∨ T.parent v = j))

@[simp] theorem mem_cutSet {n : ℕ} (T : LabeledTree n) (i j v : Fin n) :
    v ∈ cutSet T i j ↔ v ≠ T.root ∧ (T.parent v = i ∨ T.parent v = j) := by
  simp [cutSet]

@[simp] theorem cutParents_eq_none_iff {n : ℕ} (T : LabeledTree n) (i j v : Fin n) :
    cutParents T i j v = none ↔ v ∈ cutSet T i j := by
  rw [mem_cutSet]
  unfold cutParents
  split <;> simp_all

theorem cutSet_eq_union {n : ℕ} (T : LabeledTree n) (i j : Fin n) :
    cutSet T i j = firstChildren T i ∪ firstChildren T j := by
  ext v
  simp [firstChildren, and_or_left]

theorem cutSet_card {n : ℕ} (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j) :
    (cutSet T i j).card = T.degree i + T.degree j := by
  rw [cutSet_eq_union, Finset.card_union_of_disjoint]
  · rfl
  · apply Finset.disjoint_left.mpr
    intro v hi hj
    simp only [firstChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hij (hi.2.symm.trans hj.2)

@[simp] theorem firstChildren_card {n : ℕ} (T : LabeledTree n) (i : Fin n) :
    (firstChildren T i).card = T.degree i := rfl

@[simp] theorem cutParents_root {n : ℕ} (T : LabeledTree n) (i j : Fin n) :
    cutParents T i j T.root = some T.root := by
  simp [cutParents, T.parent_root]

/-- Given the cut parent map, assigning its missing edges to `i` or `j`
recovers the entire original parent function. -/
theorem parent_eq_cutParents {n : ℕ} (T : LabeledTree n) (i j v : Fin n) :
    T.parent v =
      match cutParents T i j v with
      | some p => p
      | none => if v ∈ firstChildren T i then i else j := by
  unfold cutParents
  by_cases h : v ≠ T.root ∧ (T.parent v = i ∨ T.parent v = j)
  · rw [ite_eq_left h]
    simp only
    by_cases hi : T.parent v = i
    · rw [ite_eq_left (by simp [firstChildren, h.1, hi])]
      exact hi
    · rw [ite_eq_right (by simp [firstChildren, hi])]
      exact h.2.resolve_left hi
  · rw [ite_eq_right h]

/-- Injectivity of the reconstruction parameters, without assumptions about
the relative ancestry of the two attachment vertices. -/
theorem tree_eq_of_cutParents_firstChildren {n : ℕ} {T U : LabeledTree n}
    (i j : Fin n) (hr : T.root = U.root)
    (hf : cutParents T i j = cutParents U i j)
    (hc : firstChildren T i = firstChildren U i) : T = U := by
  apply LabeledTree.ext hr
  funext v
  rw [parent_eq_cutParents T i j v, parent_eq_cutParents U i j v, hf, hc]

/-- All degrees away from the attachment vertices can be read directly from
the cut map and the root. -/
theorem degree_eq_card_cutParents {n : ℕ} (T : LabeledTree n) (i j k : Fin n)
    (hki : k ≠ i) (hkj : k ≠ j) :
    T.degree k =
      (Finset.univ.filter (fun v => v ≠ T.root ∧ cutParents T i j v = some k)).card := by
  unfold LabeledTree.degree
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hp⟩
    exact ⟨hv, by simp [cutParents, hp, hki, hkj]⟩
  · rintro ⟨hv, hp⟩
    refine ⟨hv, ?_⟩
    unfold cutParents at hp
    by_cases h : v ≠ T.root ∧ (T.parent v = i ∨ T.parent v = j)
    · rw [ite_eq_left h] at hp
      cases hp
    · rw [ite_eq_right h] at hp
      exact Option.some.inj hp

end CriticalTrees.Optimality
