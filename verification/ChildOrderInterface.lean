module
import CriticalTrees.Tree.Labeled
import CriticalTrees.Tree.Basic
namespace CriticalTrees.LabeledTree

abbrev Child {n : ℕ} (T : LabeledTree n) (v : Fin n) :=
  {w : Fin n // w ≠ T.root ∧ T.parent w = v}

abbrev ChildOrder {n : ℕ} (T : LabeledTree n) (v : Fin n) :=
  Fin (T.degree v) ≃ T.Child v

-- The canonical finite recursive tree construction from genuine child orders.
-- Its inputs provide an ordering of exactly the actual children, with no
-- convergence, counting identity or expected conclusion assumed.
#check (∀ {n : ℕ} (T : LabeledTree n) (O : ∀ v : Fin n, T.ChildOrder v),
  ∃! f : Fin n → PlaneTree, ∀ v : Fin n,
    f v = PlaneTree.node (List.ofFn (fun i : Fin (T.degree v) => f (O v i).val)))

#check (∀ {n : ℕ} (T : LabeledTree n) (v : Fin n),
  Fintype.card (T.Child v) = T.degree v)
end CriticalTrees.LabeledTree
