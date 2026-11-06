module

public import CriticalTrees.Tree.Geometry
public import CriticalTrees.Tree.DFS

/-!
# Characterizing a bound on every vertex degree
-/

@[expose] public section

namespace CriticalTrees.PlaneTree

/-- The maximal degree is at most `N` exactly when every entry of the DFS
degree list is at most `N`. -/
theorem maxDegree_le_iff_forall_mem_degrees (t : PlaneTree) (N : ℕ) :
    t.maxDegree ≤ N ↔ ∀ d ∈ t.degrees, d ≤ N := by
  classical
  unfold maxDegree
  rw [Finset.sup_le_iff]
  constructor
  · intro h d hd
    have hsome : some d ∈ t.degrees.map some := List.mem_map.mpr ⟨d, hd, rfl⟩
    rw [← t.map_fringe?_vertices_rootDegree] at hsome
    obtain ⟨u, hu, hval⟩ := List.mem_map.mp hsome
    have hdegree : ((t.fringe? u).map rootDegree).getD 0 = d := by
      simpa using congrArg (fun x : Option ℕ => x.getD 0) hval
    rw [← hdegree]
    exact h u (List.mem_toFinset.mpr hu)
  · intro h u hu
    have hu' : u ∈ t.vertices := List.mem_toFinset.mp hu
    have hmem : (t.fringe? u).map rootDegree ∈ t.degrees.map some := by
      rw [← t.map_fringe?_vertices_rootDegree]
      exact List.mem_map.mpr ⟨u, hu', rfl⟩
    obtain ⟨d, hd, hopt⟩ := List.mem_map.mp hmem
    have hbound : d ≤ N := h d hd
    cases hfringe : t.fringe? u with
    | none => simp [hfringe] at hopt
    | some s =>
      simp only [hfringe, Option.map_some, Option.some.injEq] at hopt
      simpa [hfringe, hopt] using hbound

end CriticalTrees.PlaneTree
