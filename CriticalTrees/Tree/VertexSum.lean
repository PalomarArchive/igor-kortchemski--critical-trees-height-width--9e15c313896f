module

public import CriticalTrees.Tree.LabeledPlane
public import CriticalTrees.Tree.DFS
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Additive degree statistics indexed by actual vertex labels -/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.PlaneTree

theorem sum_degrees_eq_sum_vertexDegree {α : Type*} [AddCommMonoid α]
    (t : PlaneTree) (f : ℕ → α) :
    (t.degrees.map f).sum = ∑ v : t.Vertex, f (t.vertexDegree v) := by
  classical
  have hlist := congrArg
    (fun l : List (Option ℕ) => (l.map (fun x => f (x.getD 0))).sum)
    t.map_fringe?_vertices_rootDegree
  simp only [List.map_map] at hlist
  change (t.vertices.map (fun u => f (((t.fringe? u).map rootDegree).getD 0))).sum =
    (t.degrees.map f).sum at hlist
  rw [← hlist]
  let e := List.Nodup.getEquiv t.vertices t.nodup_vertices
  rw [← Fintype.sum_equiv e (fun i => f (t.vertexDegree (e i)))
    (fun v => f (t.vertexDegree v)) (fun _ => rfl)]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map, List.getElem_ofFn]
  rfl

end CriticalTrees.PlaneTree

namespace CriticalTrees.LabeledPlaneTree

theorem sum_degrees_eq_sum_forget_degree {n : ℕ} {α : Type*} [AddCommMonoid α]
    (p : LabeledPlaneTree n) (f : ℕ → α) :
    (p.tree.degrees.map f).sum = ∑ i : Fin n, f (p.forget.degree i) := by
  rw [p.tree.sum_degrees_eq_sum_vertexDegree]
  exact Fintype.sum_equiv p.label _ _ (fun v => by rw [p.forget_degree])

theorem degree_multiset_eq {n : ℕ} (p : LabeledPlaneTree n) :
    (List.ofFn p.forget.degree : Multiset ℕ) = (p.tree.degrees : Multiset ℕ) := by
  have hs (l : List ℕ) : (l.map (fun k => ({k} : Multiset ℕ))).sum =
      (l : Multiset ℕ) := by
    simpa only [Multiset.map_coe, Multiset.sum_coe] using
      Multiset.sum_map_singleton (l : Multiset ℕ)
  have h := p.sum_degrees_eq_sum_forget_degree (fun k => ({k} : Multiset ℕ))
  rw [hs, ← List.sum_ofFn] at h
  have hs' := hs (List.ofFn p.forget.degree)
  rw [List.map_ofFn] at hs'
  exact hs'.symm.trans h.symm

end CriticalTrees.LabeledPlaneTree
