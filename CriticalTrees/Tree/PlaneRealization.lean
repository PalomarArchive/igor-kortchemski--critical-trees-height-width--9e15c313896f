module

public import CriticalTrees.Tree.ChildOrder
public import CriticalTrees.Tree.LabeledPlane
public import CriticalTrees.Tree.VertexExt
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Reconstructing distinct vertex occurrences from child orders

An address follows the prescribed order of each actual labelled child fibre.
Conversely the parent chain gives every label a unique address. These maps
retain labels when two child fringe shapes happen to be equal.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.LabeledTree

variable {n : ℕ}

/-- Child index of a nonroot label in its parent's specified order.
The value at the root is unused in every child-index characterization. -/
def childIndexNat (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) (w : Fin n) : ℕ :=
  if hw : w = T.root then 0 else ((O (T.parent w)).symm ⟨w, hw, rfl⟩).val

theorem childIndexNat_lt (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (w : Fin n) (hw : w ≠ T.root) : T.childIndexNat O w < T.degree (T.parent w) := by
  simp only [childIndexNat, dite_eq_right hw]
  exact ((O (T.parent w)).symm ⟨w, hw, rfl⟩).isLt

theorem childIndexNat_spec (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (w : Fin n) (hw : w ≠ T.root) :
    (O (T.parent w) ⟨T.childIndexNat O w, T.childIndexNat_lt O w hw⟩).val = w := by
  have h := congrArg Subtype.val ((O (T.parent w)).apply_symm_apply ⟨w, hw, rfl⟩)
  simpa only [childIndexNat, dite_eq_right hw] using h

@[simp] theorem childIndexNat_child (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (v : Fin n) (i : Fin (T.degree v)) : T.childIndexNat O (O v i).val = i.val := by
  have hw := (O v i).property.1
  have hp := (O v i).property.2
  have hi : T.childIndexNat O (O v i).val < T.degree v := by
    simpa only [hp] using T.childIndexNat_lt O (O v i).val hw
  have hs : (O v ⟨T.childIndexNat O (O v i).val, hi⟩).val = (O v i).val := by
    have hgen : ∀ (w x : Fin n) (hw : w ≠ T.root) (hp : T.parent w = x)
        (hindex : T.childIndexNat O w < T.degree x),
        (O x ⟨T.childIndexNat O w, hindex⟩).val = w := by
      intro w x hw hp hindex
      subst x
      exact T.childIndexNat_spec O w hw
    exact hgen _ _ hw hp hi
  exact congrArg Fin.val ((O v).injective (Subtype.ext hs))

/-- Unique ordered address obtained by following the labelled parent chain. -/
noncomputable def addressOf (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (w : Fin n) : List ℕ :=
  if _hw : w = T.root then [] else T.addressOf O (T.parent w) ++ [T.childIndexNat O w]
termination_by T.depth w
decreasing_by
  have h := T.depth_eq_parent_add_one w _hw
  omega

theorem addressOf_eq (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) (w : Fin n) :
    T.addressOf O w =
      if _hw : w = T.root then [] else T.addressOf O (T.parent w) ++ [T.childIndexNat O w] := by
  rw [addressOf]

@[simp] theorem addressOf_root (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    T.addressOf O T.root = [] := by
  rw [addressOf_eq, dite_eq_left rfl]

@[simp] theorem addressOf_child (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (v : Fin n) (i : Fin (T.degree v)) :
    T.addressOf O (O v i).val = T.addressOf O v ++ [i.val] := by
  rw [addressOf_eq, dite_eq_right (O v i).property.1, (O v i).property.2, childIndexNat_child]

theorem length_addressOf (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) (w : Fin n) :
    (T.addressOf O w).length = T.depth w := by
  induction w using (measure T.depth).wf.induction with
  | h w ih =>
    rw [addressOf_eq]
    split_ifs with hw
    · subst w
      simp
    · have hd := T.depth_eq_parent_add_one w hw
      have hlt : T.depth (T.parent w) < T.depth w := by omega
      rw [List.length_append, List.length_singleton, ih (T.parent w) hlt]
      exact hd.symm

/-- Follow an ordered child address, failing exactly at an invalid index. -/
def followOrders (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    Fin n → List ℕ → Option (Fin n)
  | v, [] => some v
  | v, i :: u =>
      if hi : i < T.degree v then T.followOrders O (O v ⟨i, hi⟩).val u else none

@[simp] theorem followOrders_nil (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (v : Fin n) : T.followOrders O v [] = some v := rfl

theorem followOrders_append (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (v : Fin n) (u a : List ℕ) :
    T.followOrders O v (u ++ a) =
      (T.followOrders O v u).bind (fun w => T.followOrders O w a) := by
  induction u generalizing v with
  | nil => simp
  | cons i u ih =>
    by_cases hi : i < T.degree v
    · simp only [List.cons_append, followOrders, dite_eq_left hi, ih]
    · simp only [List.cons_append, followOrders, dite_eq_right hi, Option.bind_none]

@[simp] theorem followOrders_singleton (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (v : Fin n) (i : Fin (T.degree v)) :
    T.followOrders O v [i.val] = some (O v i).val := by
  simp [followOrders, i.isLt]

theorem followOrders_addressOf (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (w : Fin n) : T.followOrders O T.root (T.addressOf O w) = some w := by
  induction w using (measure T.depth).wf.induction with
  | h w ih =>
    by_cases hw : w = T.root
    · subst w
      simp
    · have hd := T.depth_eq_parent_add_one w hw
      have hlt : T.depth (T.parent w) < T.depth w := by omega
      rw [addressOf_eq, dite_eq_right hw, followOrders_append, ih (T.parent w) hlt]
      simp only [Option.bind_some]
      have hsingle := T.followOrders_singleton O (T.parent w)
        ⟨T.childIndexNat O w, T.childIndexNat_lt O w hw⟩
      exact hsingle.trans (congrArg some (T.childIndexNat_spec O w hw))

/-- Traversal appends exactly the address that was traversed. -/
theorem addressOf_followOrders (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (v w : Fin n) (u : List ℕ) (h : T.followOrders O v u = some w) :
    T.addressOf O w = T.addressOf O v ++ u := by
  induction u generalizing v w with
  | nil =>
    have heq : v = w := Option.some.inj h
    subst w
    simp
  | cons i u ih =>
    by_cases hi : i < T.degree v
    · have hu : T.followOrders O (O v ⟨i, hi⟩).val u = some w := by
        simpa only [followOrders, dite_eq_left hi] using h
      have ha := ih _ _ hu
      simpa only [addressOf_child, List.append_assoc, List.singleton_append] using ha
    · simp only [followOrders, dite_eq_right hi, reduceCtorEq] at h

theorem addressOf_followOrders_root (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (w : Fin n) (u : List ℕ) (h : T.followOrders O T.root u = some w) :
    T.addressOf O w = u := by
  simpa only [addressOf_root, List.nil_append] using T.addressOf_followOrders O T.root w u h

theorem addressOf_injective (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    Function.Injective (T.addressOf O) := by
  intro v w hvw
  have h := congrArg (T.followOrders O T.root) hvw
  simpa only [followOrders_addressOf, Option.some.injEq] using h

/-- The recursively built shape follows precisely the specified labelled orders. -/
theorem fringe?_buildSubtree (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (v : Fin n) (u : List ℕ) :
    (T.buildSubtree O v).fringe? u =
      (T.followOrders O v u).map (T.buildSubtree O) := by
  induction u generalizing v with
  | nil => simp
  | cons i u ih =>
    rw [buildSubtree_eq_node, PlaneTree.fringe?_node_cons, List.getElem?_ofFn]
    by_cases hi : i < T.degree v
    · simp only [dite_eq_left hi, Option.bind_some, followOrders]
      exact ih (O v ⟨i, hi⟩).val
    · simp [hi, followOrders]

theorem isVertex_buildSubtree_iff (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (v : Fin n) (u : List ℕ) :
    (T.buildSubtree O v).IsVertex u ↔ ∃ w, T.followOrders O v u = some w := by
  rw [PlaneTree.IsVertex, fringe?_buildSubtree]
  cases h : T.followOrders O v u <;> simp

/-- All root-shape vertex occurrences are exactly the distinct reconstructed labels. -/
theorem mem_vertices_buildRoot_iff (T : LabeledTree n) (O : ∀ v, T.ChildOrder v)
    (u : List ℕ) :
    u ∈ (T.buildSubtree O T.root).vertices ↔ ∃ w, T.addressOf O w = u := by
  rw [PlaneTree.mem_vertices_iff, isVertex_buildSubtree_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, T.addressOf_followOrders_root O w u hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, T.followOrders_addressOf O w⟩

/-- The root shape has one occurrence for each original label, even with equal siblings. -/
noncomputable def realizationVertexEquiv (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    Fin n ≃ (T.buildSubtree O T.root).Vertex :=
  Equiv.ofBijective
    (fun w => ⟨T.addressOf O w,
      (T.mem_vertices_buildRoot_iff O _).mpr ⟨w, rfl⟩⟩)
    ⟨by
      intro v w h
      exact T.addressOf_injective O (congrArg Subtype.val h), by
      intro u
      obtain ⟨w, hw⟩ := (T.mem_vertices_buildRoot_iff O u.val).mp u.property
      exact ⟨w, Subtype.ext hw⟩⟩

@[simp] theorem realizationVertexEquiv_val (T : LabeledTree n)
    (O : ∀ v, T.ChildOrder v) (w : Fin n) :
    (T.realizationVertexEquiv O w).val = T.addressOf O w := rfl

@[simp] theorem realizationVertexEquiv_root (T : LabeledTree n)
    (O : ∀ v, T.ChildOrder v) :
    T.realizationVertexEquiv O T.root = (T.buildSubtree O T.root).rootVertex := by
  apply Subtype.ext
  exact T.addressOf_root O

theorem realizationVertexEquiv_parent (T : LabeledTree n)
    (O : ∀ v, T.ChildOrder v) (w : Fin n) :
    (T.buildSubtree O T.root).vertexParent (T.realizationVertexEquiv O w) =
      T.realizationVertexEquiv O (T.parent w) := by
  by_cases hw : w = T.root
  · subst w
    simp [T.parent_root]
  · apply Subtype.ext
    change (T.addressOf O w).dropLast = T.addressOf O (T.parent w)
    rw [addressOf_eq, dite_eq_right hw]
    exact List.dropLast_concat

theorem size_buildRoot (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    (T.buildSubtree O T.root).size = n := by
  have h := Fintype.card_congr (T.realizationVertexEquiv O)
  simpa only [Fintype.card_fin, PlaneTree.card_vertex] using h.symm

/-- The genuine labelled plane realization of a family of actual child orders. -/
noncomputable def realize (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    LabeledPlaneTree n where
  tree := T.buildSubtree O T.root
  size_eq := T.size_buildRoot O
  label := (T.realizationVertexEquiv O).symm

@[simp] theorem forget_realize (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    (T.realize O).forget = T := by
  apply LabeledTree.ext
  · change (T.realizationVertexEquiv O).symm (T.buildSubtree O T.root).rootVertex = T.root
    rw [← realizationVertexEquiv_root]
    exact (T.realizationVertexEquiv O).symm_apply_apply T.root
  · funext w
    change (T.realizationVertexEquiv O).symm
      ((T.buildSubtree O T.root).vertexParent (T.realizationVertexEquiv O w)) = T.parent w
    rw [realizationVertexEquiv_parent]
    exact (T.realizationVertexEquiv O).symm_apply_apply (T.parent w)

end CriticalTrees.LabeledTree
