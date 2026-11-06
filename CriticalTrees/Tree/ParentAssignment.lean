module

public import CriticalTrees.Tree.Compression

/-! # Rooted parent assignments and their connected part

A parent assignment may have cycles away from its root. Requiring every vertex
to reach the root recovers exactly the existing labeled-tree carrier.
-/

@[expose] public section

namespace CriticalTrees

structure ParentAssignment (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  parent_root : parent root = root

namespace ParentAssignment

variable {n : ℕ}

@[ext] theorem ext {s t : ParentAssignment n} (hr : s.root = t.root)
    (hp : s.parent = t.parent) : s = t := by
  cases s
  cases t
  cases hr
  cases hp
  rfl

instance : Finite (ParentAssignment n) :=
  Finite.of_injective (fun P => (P.root, P.parent)) (by
    intro P Q h
    exact ext (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable instance : Fintype (ParentAssignment n) := Fintype.ofFinite _

def degree (P : ParentAssignment n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ P.root ∧ P.parent w = v)).card

def Connected (P : ParentAssignment n) : Prop :=
  ∀ v : Fin n, ∃ k : ℕ, P.parent^[k] v = P.root

def toTree (P : ParentAssignment n) (h : P.Connected) : LabeledTree n where
  root := P.root
  parent := P.parent
  parent_root := P.parent_root
  reachesRoot := h

def ofTree (T : LabeledTree n) : ParentAssignment n where
  root := T.root
  parent := T.parent
  parent_root := T.parent_root

@[simp] theorem degree_toTree (P : ParentAssignment n) (h : P.Connected) :
    (P.toTree h).degree = P.degree := rfl

@[simp] theorem degree_ofTree (T : LabeledTree n) : (ofTree T).degree = T.degree := rfl

theorem ofTree_connected (T : LabeledTree n) : (ofTree T).Connected := T.reachesRoot

def connectedEquivTree : {P : ParentAssignment n // P.Connected} ≃ LabeledTree n where
  toFun P := P.val.toTree P.property
  invFun T := ⟨ofTree T, ofTree_connected T⟩
  left_inv P := by apply Subtype.ext; rfl
  right_inv T := rfl

abbrev DegreeSpace (d : Fin n → ℕ) := {P : ParentAssignment n // P.degree = d}

def connectedDegreeEquiv (d : Fin n → ℕ) :
    {P : DegreeSpace d // P.val.Connected} ≃ Compression.DegreeFiber d where
  toFun P := ⟨P.val.val.toTree P.property, P.val.property⟩
  invFun T := ⟨⟨ofTree T.val, T.property⟩, ofTree_connected T.val⟩
  left_inv P := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv T := by apply Subtype.ext; rfl

end ParentAssignment
end CriticalTrees
