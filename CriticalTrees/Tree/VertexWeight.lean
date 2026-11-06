module

public import CriticalTrees.Tree.LabeledPlane
public import CriticalTrees.Tree.Weight
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Product weights indexed by actual vertex labels -/

@[expose] public section

open scoped BigOperators ENNReal

namespace CriticalTrees.PlaneTree

theorem weight_eq_prod_vertexDegree (t : PlaneTree) (q : ℕ → ℝ≥0∞) :
    t.weight q = ∏ v : t.Vertex, q (t.vertexDegree v) := by
  classical
  have hlist := congrArg (fun l : List (Option ℕ) => (l.map (fun x => q (x.getD 0))).prod)
    t.map_fringe?_vertices_rootDegree
  simp only [List.map_map] at hlist
  change (t.vertices.map (fun u => q (((t.fringe? u).map rootDegree).getD 0))).prod =
    (t.degrees.map q).prod at hlist
  rw [weight, ← hlist]
  let e := List.Nodup.getEquiv t.vertices t.nodup_vertices
  rw [← Fintype.prod_equiv e (fun i => q (t.vertexDegree (e i)))
    (fun v => q (t.vertexDegree v)) (fun _ => rfl)]
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map, List.getElem_ofFn]
  rfl

end CriticalTrees.PlaneTree

namespace CriticalTrees.LabeledPlaneTree

theorem weight_eq_prod_forget_degree {n : ℕ} (p : LabeledPlaneTree n)
    (q : ℕ → ℝ≥0∞) :
    p.tree.weight q = ∏ i : Fin n, q (p.forget.degree i) := by
  rw [p.tree.weight_eq_prod_vertexDegree]
  exact Fintype.prod_equiv p.label _ _ (fun v => by rw [p.forget_degree])

end CriticalTrees.LabeledPlaneTree
