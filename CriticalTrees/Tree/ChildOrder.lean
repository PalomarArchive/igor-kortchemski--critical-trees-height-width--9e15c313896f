module

public import CriticalTrees.Tree.Labeled
public import CriticalTrees.Tree.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

/-!
# Ordering the children of a rooted labelled tree

Child orders enumerate the actual distinct labels in each parent fibre.
Well-founded recursion constructs the corresponding finite plane subtrees.
The root shape alone does not retain a vertex labelling; the full labelled
plane-tree reconstruction and its fibre equivalence remain separate work.
-/

@[expose] public section
open scoped BigOperators
namespace CriticalTrees.LabeledTree
variable {n : ℕ}

/-- Actual children, with the artificial root self-edge excluded. -/
abbrev Child (T : LabeledTree n) (v : Fin n) :=
  {w : Fin n // w ≠ T.root ∧ T.parent w = v}

/-- An ordering of exactly the genuine children of a labelled vertex. -/
abbrev ChildOrder (T : LabeledTree n) (v : Fin n) :=
  Fin (T.degree v) ≃ T.Child v

theorem card_child (T : LabeledTree n) (v : Fin n) :
    Fintype.card (T.Child v) = T.degree v := by
  exact Fintype.card_subtype _

/-- A finite enumeration exists even at a leaf, where it is the unique empty
equivalence. It is a choice of order, not part of the nonplane carrier. -/
noncomputable def defaultChildOrder (T : LabeledTree n) (v : Fin n) : T.ChildOrder v :=
  (Fintype.equivFinOfCardEq (T.card_child v)).symm

theorem card_childOrder (T : LabeledTree n) (v : Fin n) :
    Fintype.card (T.ChildOrder v) = (T.degree v).factorial := by
  rw [Fintype.card_equiv (T.defaultChildOrder v), Fintype.card_fin]

/-- The product of local ordering counts; the plane-forgetting fibre still
requires its own reconstruction equivalence before this counts that fibre. -/
theorem card_childOrders (T : LabeledTree n) :
    Fintype.card (∀ v : Fin n, T.ChildOrder v) = ∏ v : Fin n, (T.degree v).factorial := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl (fun v _ => T.card_childOrder v)

theorem depth_child (T : LabeledTree n) (v : Fin n) (w : T.Child v) :
    T.depth w.val = T.depth v + 1 := by
  have h := T.depth_eq_parent_add_one w.val w.property.1
  rwa [w.property.2] at h

theorem child_remaining_lt (T : LabeledTree n) (v : Fin n) (w : T.Child v) :
    n - T.depth w.val < n - T.depth v := by
  have h := T.depth_child v w
  have hlt := T.depth_lt_size v
  omega

/-- Build the plane subtree below an original vertex in the prescribed child
orders. The number of levels left strictly decreases at every recursive call. -/
noncomputable def buildSubtree (T : LabeledTree n) (O : ∀ v : Fin n, T.ChildOrder v)
    (v : Fin n) : PlaneTree :=
  PlaneTree.node (List.ofFn (fun i : Fin (T.degree v) => buildSubtree T O (O v i).val))
termination_by n - T.depth v
decreasing_by exact T.child_remaining_lt v (O v i)

theorem buildSubtree_eq_node (T : LabeledTree n) (O : ∀ v : Fin n, T.ChildOrder v)
    (v : Fin n) :
    T.buildSubtree O v =
      PlaneTree.node (List.ofFn (fun i : Fin (T.degree v) => T.buildSubtree O (O v i).val)) := by
  rw [buildSubtree]

/-- The recursive equations determine every subtree uniquely, not only the
unlabelled root shape. -/
theorem buildSubtree_unique (T : LabeledTree n) (O : ∀ v : Fin n, T.ChildOrder v)
    (f : Fin n → PlaneTree)
    (hf : ∀ v : Fin n,
      f v = PlaneTree.node (List.ofFn (fun i : Fin (T.degree v) => f (O v i).val)))
    (v : Fin n) : f v = T.buildSubtree O v := by
  induction v using (measure (fun v : Fin n => n - T.depth v)).wf.induction with
  | h v ih =>
    rw [hf v, buildSubtree_eq_node]
    apply congrArg PlaneTree.node
    apply congrArg List.ofFn
    funext i
    exact ih (O v i).val (T.child_remaining_lt v (O v i))

/-- The exact reviewed finite recursive-construction ingredient for the
plane-realization branch. It does not assert the full labelled fibre bijection. -/
theorem exists_unique_recursive_subtree (T : LabeledTree n)
    (O : ∀ v : Fin n, T.ChildOrder v) :
    ∃! f : Fin n → PlaneTree, ∀ v : Fin n,
      f v = PlaneTree.node (List.ofFn (fun i : Fin (T.degree v) => f (O v i).val)) := by
  refine ⟨T.buildSubtree O, T.buildSubtree_eq_node O, ?_⟩
  intro f hf
  funext v
  exact T.buildSubtree_unique O f hf v

@[simp] theorem rootDegree_buildSubtree (T : LabeledTree n)
    (O : ∀ v : Fin n, T.ChildOrder v) (v : Fin n) :
    (T.buildSubtree O v).rootDegree = T.degree v := by
  rw [buildSubtree_eq_node]
  simp [PlaneTree.rootDegree]

end CriticalTrees.LabeledTree
