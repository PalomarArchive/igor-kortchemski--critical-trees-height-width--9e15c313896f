module
import CriticalTrees.Tree.Geometry
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
namespace CriticalTrees

-- Proposed source-facing carrier; this file is not in the library closure.
-- Every vertex reaches the fixed root under repeated application of parent.
structure LabeledTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  parent_root : parent root = root
  reachesRoot : ∀ v : Fin n, ∃ k : ℕ, parent^[k] v = root

namespace LabeledTree
noncomputable def depth {n : ℕ} (t : LabeledTree n) (v : Fin n) : ℕ :=
  Nat.find (t.reachesRoot v)

-- The root's artificial self-parent edge is excluded from offspring counts.
def degree {n : ℕ} (t : LabeledTree n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ t.root ∧ t.parent w = v)).card

noncomputable def height {n : ℕ} (t : LabeledTree n) : ℕ :=
  Finset.univ.sup t.depth

#check (∀ n : ℕ, Finite (LabeledTree n))
#check (∀ {n : ℕ} (_t : LabeledTree n), 0 < n)
#check (∀ {n : ℕ} (t : LabeledTree n), t.depth t.root = 0)
#check (∀ {n : ℕ} (t : LabeledTree n) (v : Fin n),
  v ≠ t.root → t.depth v = t.depth (t.parent v) + 1)
#check (∀ {n : ℕ} (t : LabeledTree n) (v : Fin n), t.depth v ≤ t.height)
#check (∀ {n : ℕ} (t : LabeledTree n), (∑ v : Fin n, t.degree v) + 1 = n)
end LabeledTree
end CriticalTrees
