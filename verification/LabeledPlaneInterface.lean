module
import CriticalTrees.Tree.Labeled
import CriticalTrees.Tree.VertexParent
namespace CriticalTrees

-- Proposed genuine labelled plane-tree carrier, outside the library closure.
structure LabeledPlaneTree (n : ℕ) where
  tree : PlaneTree
  size_eq : tree.size = n
  label : tree.Vertex ≃ Fin n

namespace PlaneTree
def vertexDegree (t : PlaneTree) (v : t.Vertex) : ℕ :=
  ((t.fringe? v.val).map rootDegree).getD 0
end PlaneTree

-- A2 target: one uniquely determined forget-order map, with all semantic
-- identifications proved rather than supplied as assumptions.
#check (∀ {n : ℕ} (p : LabeledPlaneTree n),
  ∃! T : LabeledTree n,
    T.root = p.label p.tree.rootVertex ∧
    (∀ v : p.tree.Vertex,
      T.parent (p.label v) = p.label (p.tree.vertexParent v)) ∧
    (∀ v : p.tree.Vertex, T.depth (p.label v) = v.val.length) ∧
    (∀ v : p.tree.Vertex, T.degree (p.label v) = p.tree.vertexDegree v) ∧
    T.height = p.tree.height)

#check (∀ (t : PlaneTree) (v : t.Vertex) (s : PlaneTree),
  t.fringe? v.val = some s → t.vertexDegree v = s.rootDegree)
end CriticalTrees
