module

public import CriticalTrees.Tree.Labeled
public import CriticalTrees.Tree.VertexParent
public import Mathlib.Logic.Equiv.Basic

/-!
# Bijectively labelled plane trees and forgetting child order

The labels are attached to actual vertex-address occurrences. Transporting
the genuine address parent map through that bijection gives a nonplane rooted
labelled tree. All parent edges, offspring degrees and root distances are
preserved. Conditional uniformity and the number of plane realizations of a
labelled nonplane tree are separate results.
-/

@[expose] public section

namespace CriticalTrees

/-- An actual plane tree with a distinct label for every vertex occurrence. -/
structure LabeledPlaneTree (n : ℕ) where
  tree : PlaneTree
  size_eq : tree.size = n
  label : tree.Vertex ≃ Fin n

namespace PlaneTree

/-- Offspring degree read from the actual fringe subtree at a valid address. -/
def vertexDegree (t : PlaneTree) (v : t.Vertex) : ℕ :=
  ((t.fringe? v.val).map rootDegree).getD 0

theorem vertexDegree_eq_of_fringe {t : PlaneTree} {v : t.Vertex} {s : PlaneTree}
    (h : t.fringe? v.val = some s) : t.vertexDegree v = s.rootDegree := by
  simp [vertexDegree, h]

/-- The `i`-th actual child address of a vertex. -/
def childVertex (t : PlaneTree) (v : t.Vertex) (i : Fin (t.vertexDegree v)) :
    t.Vertex :=
  ⟨v.val ++ [i.val], by
    obtain ⟨s, hs⟩ := (t.mem_vertices_iff v.val).mp v.property
    apply (t.mem_vertices_iff _).mpr
    apply (isVertex_append_singleton_iff hs i.val).mpr
    simpa only [vertexDegree_eq_of_fringe hs] using i.isLt⟩

@[simp] theorem childVertex_val (t : PlaneTree) (v : t.Vertex)
    (i : Fin (t.vertexDegree v)) : (t.childVertex v i).val = v.val ++ [i.val] := rfl

theorem childVertex_ne_root (t : PlaneTree) (v : t.Vertex)
    (i : Fin (t.vertexDegree v)) : t.childVertex v i ≠ t.rootVertex := by
  intro h
  have hlength := congrArg (fun w : t.Vertex => w.val.length) h
  simp only [childVertex_val, rootVertex_val, List.length_append, List.length_singleton,
    List.length_nil] at hlength
  omega

@[simp] theorem vertexParent_childVertex (t : PlaneTree) (v : t.Vertex)
    (i : Fin (t.vertexDegree v)) : t.vertexParent (t.childVertex v i) = v := by
  apply Subtype.ext
  exact List.dropLast_concat

theorem childVertex_injective (t : PlaneTree) (v : t.Vertex) :
    Function.Injective (t.childVertex v) := by
  intro i j hij
  have hval := congrArg Subtype.val hij
  have hsingleton := List.append_cancel_left hval
  apply Fin.ext
  exact List.singleton_injective hsingleton

/-- Every nonroot child of a vertex has its unique appended child index. -/
theorem exists_childVertex (t : PlaneTree) (v w : t.Vertex)
    (hw : w ≠ t.rootVertex) (hp : t.vertexParent w = v) :
    ∃ i : Fin (t.vertexDegree v), t.childVertex v i = w := by
  have hne : w.val ≠ [] := by
    intro hnil
    apply hw
    exact Subtype.ext hnil
  have hparent : w.val.dropLast = v.val := congrArg Subtype.val hp
  have haddress : v.val ++ [w.val.getLast hne] = w.val := by
    rw [← hparent]
    exact List.dropLast_append_getLast hne
  obtain ⟨s, hs⟩ := (t.mem_vertices_iff v.val).mp v.property
  have hindex : w.val.getLast hne < s.rootDegree := by
    apply (isVertex_append_singleton_iff hs _).mp
    rw [haddress]
    exact (t.mem_vertices_iff w.val).mp w.property
  have hindex' : w.val.getLast hne < t.vertexDegree v := by
    simpa only [vertexDegree_eq_of_fringe hs] using hindex
  refine ⟨⟨w.val.getLast hne, hindex'⟩, ?_⟩
  exact Subtype.ext haddress

/-- The ordered child indices enumerate exactly the genuine parent fibre. -/
noncomputable def childAddressEquiv (t : PlaneTree) (v : t.Vertex) :
    Fin (t.vertexDegree v) ≃
      {w : t.Vertex // w ≠ t.rootVertex ∧ t.vertexParent w = v} :=
  Equiv.ofBijective
    (fun i => ⟨t.childVertex v i, t.childVertex_ne_root v i, t.vertexParent_childVertex v i⟩)
    ⟨by
      intro i j hij
      exact t.childVertex_injective v (congrArg Subtype.val hij), by
      intro w
      obtain ⟨i, hi⟩ := t.exists_childVertex v w.val w.property.1 w.property.2
      exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem childAddressEquiv_apply_val (t : PlaneTree) (v : t.Vertex)
    (i : Fin (t.vertexDegree v)) : (t.childAddressEquiv v i).val = t.childVertex v i := rfl

end PlaneTree

namespace LabeledPlaneTree

variable {n : ℕ}

theorem size_pos (p : LabeledPlaneTree n) : 0 < n := by
  rw [← p.size_eq]
  exact p.tree.size_pos

instance : IsEmpty (LabeledPlaneTree 0) := ⟨fun p => Nat.not_lt_zero _ p.size_pos⟩

/-- Parent iteration transported through the actual vertex labelling. -/
theorem conjugate_vertexParent_iterate (p : LabeledPlaneTree n) (k : ℕ)
    (v : p.tree.Vertex) :
    (fun w => p.label (p.tree.vertexParent (p.label.symm w)))^[k] (p.label v) =
      p.label (p.tree.vertexParent^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp

/-- Forget sibling order while retaining every actual labelled parent edge. -/
def forget (p : LabeledPlaneTree n) : LabeledTree n where
  root := p.label p.tree.rootVertex
  parent w := p.label (p.tree.vertexParent (p.label.symm w))
  parent_root := by simp
  reachesRoot w := by
    obtain ⟨k, hk⟩ := p.tree.vertex_reaches_root (p.label.symm w)
    refine ⟨k, ?_⟩
    have hi := p.conjugate_vertexParent_iterate k (p.label.symm w)
    simpa only [Equiv.apply_symm_apply, hk] using hi

@[simp] theorem forget_root (p : LabeledPlaneTree n) :
    p.forget.root = p.label p.tree.rootVertex := rfl

@[simp] theorem forget_parent (p : LabeledPlaneTree n) (v : p.tree.Vertex) :
    p.forget.parent (p.label v) = p.label (p.tree.vertexParent v) := by
  simp [forget]

theorem forget_parent_iterate (p : LabeledPlaneTree n) (k : ℕ) (v : p.tree.Vertex) :
    p.forget.parent^[k] (p.label v) = p.label (p.tree.vertexParent^[k] v) :=
  p.conjugate_vertexParent_iterate k v

theorem forget_iterate_eq_root_iff (p : LabeledPlaneTree n) (v : p.tree.Vertex)
    (k : ℕ) : p.forget.parent^[k] (p.label v) = p.forget.root ↔ v.val.length ≤ k := by
  rw [forget_parent_iterate, forget_root, p.label.injective.eq_iff]
  exact p.tree.iterate_vertexParent_eq_root_iff v k

/-- Actual root distance is the length of the original vertex address. -/
@[simp] theorem forget_depth (p : LabeledPlaneTree n) (v : p.tree.Vertex) :
    p.forget.depth (p.label v) = v.val.length := by
  apply Nat.le_antisymm
  · apply p.forget.depth_le_of_iterate_eq_root (p.label v)
    exact (p.forget_iterate_eq_root_iff v _).mpr le_rfl
  · exact (p.forget_iterate_eq_root_iff v _).mp (p.forget.iterate_depth (p.label v))

/-- The labelling bijects the plane and nonplane genuine child fibres. -/
def forgetChildEquiv (p : LabeledPlaneTree n) (v : p.tree.Vertex) :
    {w : p.tree.Vertex // w ≠ p.tree.rootVertex ∧ p.tree.vertexParent w = v} ≃
      {w : Fin n // w ≠ p.forget.root ∧ p.forget.parent w = p.label v} :=
  p.label.subtypeEquiv (by
    intro w
    rw [forget_root, forget_parent]
    constructor
    · rintro ⟨hneq, hp⟩
      exact ⟨fun heq => hneq (p.label.injective heq), congrArg p.label hp⟩
    · rintro ⟨hneq, hp⟩
      exact ⟨fun heq => hneq (congrArg p.label heq), p.label.injective hp⟩)

/-- Forgetting order preserves the exact offspring count of every vertex. -/
@[simp] theorem forget_degree (p : LabeledPlaneTree n) (v : p.tree.Vertex) :
    p.forget.degree (p.label v) = p.tree.vertexDegree v := by
  classical
  calc
    p.forget.degree (p.label v) =
        Fintype.card {w : Fin n // w ≠ p.forget.root ∧ p.forget.parent w = p.label v} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin (p.tree.vertexDegree v)) :=
      (Fintype.card_congr ((p.tree.childAddressEquiv v).trans (p.forgetChildEquiv v))).symm
    _ = p.tree.vertexDegree v := Fintype.card_fin _

/-- The maximum root distance agrees with the actual plane-tree height. -/
@[simp] theorem forget_height (p : LabeledPlaneTree n) :
    p.forget.height = p.tree.height := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨v, rfl⟩ := p.label.surjective i
    rw [forget_depth]
    exact p.tree.length_le_height v.property
  · apply Finset.sup_le
    intro u hu
    let v : p.tree.Vertex := ⟨u, List.mem_toFinset.mp hu⟩
    have hd := p.forget.depth_le_height (p.label v)
    rw [forget_depth] at hd
    exact hd

/-- Root and parent intertwining already determine the forget-order tree uniquely. -/
theorem forget_unique (p : LabeledPlaneTree n) (T : LabeledTree n)
    (hroot : T.root = p.label p.tree.rootVertex)
    (hparent : ∀ v : p.tree.Vertex,
      T.parent (p.label v) = p.label (p.tree.vertexParent v)) : T = p.forget := by
  apply LabeledTree.ext hroot
  funext i
  obtain ⟨v, rfl⟩ := p.label.surjective i
  rw [hparent, forget_parent]

/-- The unique genuine forget-order tree, with all geometric identifications. -/
theorem exists_unique_forget (p : LabeledPlaneTree n) :
    ∃! T : LabeledTree n,
      T.root = p.label p.tree.rootVertex ∧
      (∀ v : p.tree.Vertex,
        T.parent (p.label v) = p.label (p.tree.vertexParent v)) ∧
      (∀ v : p.tree.Vertex, T.depth (p.label v) = v.val.length) ∧
      (∀ v : p.tree.Vertex, T.degree (p.label v) = p.tree.vertexDegree v) ∧
      T.height = p.tree.height := by
  refine ⟨p.forget, ?_, ?_⟩
  · exact ⟨p.forget_root, p.forget_parent, p.forget_depth, p.forget_degree, p.forget_height⟩
  · intro T hT
    exact p.forget_unique T hT.1 hT.2.1

end LabeledPlaneTree
end CriticalTrees
