module

public import CriticalTrees.Tree.Geometry

/-! # Finite plane trees are determined by their actual vertex addresses -/

@[expose] public section
namespace CriticalTrees.PlaneTree

/-- Prefix-address membership determines the full ordered tree, including
multiplicities of equal-shaped child subtrees. -/
theorem eq_of_isVertex_iff (t s : PlaneTree)
    (h : ∀ u : List ℕ, t.IsVertex u ↔ s.IsVertex u) : t = s := by
  induction t generalizing s with
  | node ts ih =>
    cases s with
    | node ss =>
      have hlt : ∀ i : ℕ, i < ts.length ↔ i < ss.length := by
        intro i
        simpa only [isVertex_singleton_iff, rootDegree, children_node] using h [i]
      have hlen : ts.length = ss.length := by
        apply Nat.le_antisymm
        · by_contra hh
          have hbad := (hlt ss.length).mp (show ss.length < ts.length by omega)
          omega
        · by_contra hh
          have hbad := (hlt ts.length).mpr (show ts.length < ss.length by omega)
          omega
      apply congrArg node
      apply List.ext_getElem hlen
      intro i hit his
      apply ih ts[i] (List.getElem_mem hit) ss[i]
      intro u
      simpa only [IsVertex, fringe?_node_cons, List.getElem?_eq_getElem hit,
        List.getElem?_eq_getElem his, Option.bind_some] using h (i :: u)

theorem eq_of_mem_vertices_iff (t s : PlaneTree)
    (h : ∀ u : List ℕ, u ∈ t.vertices ↔ u ∈ s.vertices) : t = s := by
  apply eq_of_isVertex_iff
  intro u
  simpa only [mem_vertices_iff] using h u

theorem eq_of_vertexSet_eq (t s : PlaneTree)
    (h : t.vertices.toFinset = s.vertices.toFinset) : t = s := by
  apply eq_of_mem_vertices_iff
  intro u
  have hh : u ∈ t.vertices.toFinset ↔ u ∈ s.vertices.toFinset := by rw [h]
  simpa only [List.mem_toFinset] using hh

end CriticalTrees.PlaneTree
