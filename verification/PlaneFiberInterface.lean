module
import CriticalTrees.Tree.ChildOrder
import CriticalTrees.Tree.LabeledPlane
import Mathlib.SetTheory.Cardinal.Finite
open scoped BigOperators
namespace CriticalTrees

-- Exact full A3 bridge: distinguish vertex labellings even when sibling
-- fringe shapes are equal. The domain contains actual labelled plane trees.
#check (∀ {n : ℕ} (T : LabeledTree n),
  Nonempty ({p : LabeledPlaneTree n // p.forget = T} ≃
    (∀ v : Fin n, T.ChildOrder v)))

#check (∀ {n : ℕ} (T : LabeledTree n),
  Nat.card {p : LabeledPlaneTree n // p.forget = T} =
    ∏ v : Fin n, (T.degree v).factorial)
end CriticalTrees
