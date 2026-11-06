module

public import CriticalTrees.Tree.Geometry
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fintype.Perm

/-! # Actual finite vertices, their parent map and labellings -/

@[expose] public section
namespace CriticalTrees.PlaneTree

/-- Vertex occurrences, rather than isomorphism classes of fringe subtrees. -/
abbrev Vertex (t : PlaneTree) := {u : List ℕ // u ∈ t.vertices}

/-- DFS enumeration identifies actual vertex occurrences with a finite interval. -/
def vertexEquiv (t : PlaneTree) : Fin t.size ≃ t.Vertex :=
  (finCongr t.length_vertices.symm).trans
    (List.Nodup.getEquiv t.vertices t.nodup_vertices)

instance (t : PlaneTree) : Fintype t.Vertex := Fintype.ofEquiv _ t.vertexEquiv

/-- The same enumeration with an explicitly specified tree size. -/
def vertexEquivOfSize (t : PlaneTree) {n : ℕ} (ht : t.size = n) : Fin n ≃ t.Vertex :=
  (finCongr ht.symm).trans t.vertexEquiv

@[simp] theorem card_vertex (t : PlaneTree) : Fintype.card t.Vertex = t.size := by
  exact (Fintype.card_congr t.vertexEquiv).symm.trans (Fintype.card_fin _)

/-- Uniform bijective vertex labellings are precisely permutations after the
fixed DFS enumeration. Repeated fringe shapes still have distinct labels. -/
def labelingEquivPerm (t : PlaneTree) {n : ℕ} (ht : t.size = n) :
    (t.Vertex ≃ Fin n) ≃ Equiv.Perm (Fin n) :=
  (t.vertexEquivOfSize ht).symm.equivCongr (Equiv.refl _)

theorem card_labelings (t : PlaneTree) {n : ℕ} (ht : t.size = n) :
    Fintype.card (t.Vertex ≃ Fin n) = n.factorial := by
  rw [Fintype.card_equiv (t.vertexEquivOfSize ht).symm, card_vertex, ht]

/-- The root occurrence has empty address. -/
def rootVertex (t : PlaneTree) : t.Vertex :=
  ⟨[], (t.mem_vertices_iff []).mpr t.isVertex_nil⟩

@[simp] theorem rootVertex_val (t : PlaneTree) : (rootVertex t).val = [] := rfl

theorem dropLast_mem_vertices {t : PlaneTree} {u : List ℕ} (hu : u ∈ t.vertices) :
    u.dropLast ∈ t.vertices := by
  obtain ⟨v, hv⟩ := u.dropLast_prefix
  apply (t.mem_vertices_iff _).mpr
  apply IsVertex.prefix (v := v)
  rw [hv]
  exact (t.mem_vertices_iff u).mp hu

/-- Delete the last address entry. The root is fixed. -/
def vertexParent (t : PlaneTree) (u : t.Vertex) : t.Vertex :=
  ⟨u.val.dropLast, dropLast_mem_vertices u.property⟩

@[simp] theorem vertexParent_val (t : PlaneTree) (u : t.Vertex) :
    (t.vertexParent u).val = u.val.dropLast := rfl

@[simp] theorem vertexParent_root (t : PlaneTree) :
    t.vertexParent t.rootVertex = t.rootVertex := by
  apply Subtype.ext
  rfl

@[simp] theorem vertexParent_length (t : PlaneTree) (u : t.Vertex) :
    (t.vertexParent u).val.length = u.val.length - 1 := List.length_dropLast

/-- Parent iteration decreases depth by exactly one until the root is reached. -/
theorem iterate_vertexParent_length (t : PlaneTree) (u : t.Vertex) (k : ℕ) :
    ((t.vertexParent^[k]) u).val.length = u.val.length - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', vertexParent_length, ih]
    omega

/-- The first root-hitting time of the actual parent map is exactly address
length, including the root at time zero. -/
theorem iterate_vertexParent_eq_root_iff (t : PlaneTree) (u : t.Vertex) (k : ℕ) :
    (t.vertexParent^[k]) u = t.rootVertex ↔ u.val.length ≤ k := by
  constructor
  · intro h
    have hh := congrArg (fun v : t.Vertex => v.val.length) h
    rw [iterate_vertexParent_length, rootVertex_val, List.length_nil] at hh
    omega
  · intro h
    apply Subtype.ext
    apply List.length_eq_zero_iff.mp
    rw [iterate_vertexParent_length]
    omega

theorem vertex_reaches_root (t : PlaneTree) (u : t.Vertex) :
    ∃ k : ℕ, (t.vertexParent^[k]) u = t.rootVertex :=
  ⟨u.val.length, (iterate_vertexParent_eq_root_iff t u _).mpr le_rfl⟩

end CriticalTrees.PlaneTree
