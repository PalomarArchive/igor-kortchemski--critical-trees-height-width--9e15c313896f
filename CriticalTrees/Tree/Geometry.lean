module

public import CriticalTrees.Tree.Vertices
public import CriticalTrees.Tree.Fringe
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Height, generations, width, and maximal degree

The root has depth zero. Width is the largest generation size; it is one for
an isolated root. Degrees count children, so the maximal degree of an isolated
root is zero. These conventions match Section 2 of `cauchy_revision.tex`.
-/

@[expose] public section

namespace CriticalTrees.PlaneTree

/-- Largest graph distance from the root to a vertex. -/
def height (t : PlaneTree) : ℕ := t.vertices.toFinset.sup List.length

/-- Largest number of vertices in one generation. -/
def width (t : PlaneTree) : ℕ :=
  (Finset.range (t.height + 1)).sup t.generationSize

/-- Largest number of children of any vertex. -/
def maxDegree (t : PlaneTree) : ℕ :=
  t.vertices.toFinset.sup (fun u => ((t.fringe? u).map rootDegree).getD 0)

@[simp] theorem height_leaf : leaf.height = 0 := by simp [height]

/-- Every vertex is at depth at most the height. -/
theorem length_le_height {t : PlaneTree} {u : List ℕ} (hu : u ∈ t.vertices) :
    u.length ≤ t.height :=
  Finset.le_sup (List.mem_toFinset.mpr hu)

/-- Every root-to-vertex path uses fewer edges than there are vertices. -/
theorem length_lt_size {t : PlaneTree} {u : List ℕ} (hu : u ∈ t.vertices) :
    u.length < t.size := by
  induction t generalizing u with
  | node ts ih =>
    rw [vertices_node] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · simp
    · obtain ⟨block, hb, hu⟩ := List.mem_flatten.mp hu
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvlt := ih ts[i] (List.getElem_mem hi) hv
      have hsum : ts[i].size ≤ (ts.map size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi))
      simp only [List.length_cons, size_node]
      omega

/-- Height is strictly smaller than the number of vertices. -/
theorem height_lt_size (t : PlaneTree) : t.height < t.size := by
  rw [height, Finset.sup_lt_iff (size_pos t)]
  intro u hu
  exact length_lt_size (List.mem_toFinset.mp hu)

/-- Generation counting agrees with the cardinality of the depth fiber. -/
theorem generationSize_eq_card (t : PlaneTree) (h : ℕ) :
    t.generationSize h = (t.vertices.toFinset.filter (fun u => u.length = h)).card := by
  symm
  exact List.Nodup.card_eq_countP (P := fun u => u.length = h) (nodup_vertices t)

/-- A generation cannot contain more vertices than the entire tree. -/
theorem generationSize_le_size (t : PlaneTree) (h : ℕ) : t.generationSize h ≤ t.size := by
  rw [generationSize_eq_card]
  calc
    _ ≤ t.vertices.toFinset.card := Finset.card_filter_le _ _
    _ = t.size := by rw [List.toFinset_card_of_nodup (nodup_vertices t), length_vertices]

/-- All generations above the height are empty. -/
theorem generationSize_eq_zero_of_height_lt {t : PlaneTree} {h : ℕ}
    (hh : t.height < h) : t.generationSize h = 0 := by
  rw [generationSize_eq_card, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hu, hul⟩ := Finset.mem_filter.mp hu
  have hle := length_le_height (List.mem_toFinset.mp hu)
  omega

/-- Each generation is bounded by the width, including those beyond the height. -/
theorem generationSize_le_width (t : PlaneTree) (h : ℕ) : t.generationSize h ≤ t.width := by
  by_cases hh : h ≤ t.height
  · exact Finset.le_sup (Finset.mem_range.mpr (by omega))
  · rw [generationSize_eq_zero_of_height_lt (by omega)]
    exact Nat.zero_le _

@[simp] theorem generationSize_leaf (h : ℕ) :
    leaf.generationSize h = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [generationSize_eq_zero_of_height_lt (by simpa using Nat.pos_of_ne_zero hh)]
    simp [hh]

@[simp] theorem width_leaf : leaf.width = 1 := by simp [width]

/-- A finite tree has a root, so its width is positive. -/
theorem one_le_width (t : PlaneTree) : 1 ≤ t.width := by
  simpa only [generationSize_zero] using generationSize_le_width t 0

/-- Width is bounded by the total number of vertices. -/
theorem width_le_size (t : PlaneTree) : t.width ≤ t.size := by
  apply Finset.sup_le
  intro h _
  exact generationSize_le_size t h

/-- The children of a vertex give distinct vertices in the next generation. -/
theorem rootDegree_le_generationSize {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) : s.rootDegree ≤ t.generationSize (u.length + 1) := by
  rw [generationSize_eq_card]
  have hcard := Finset.card_le_card_of_injOn (fun i : ℕ => u ++ [i])
    (s := Finset.range s.rootDegree)
    (t := t.vertices.toFinset.filter (fun v => v.length = u.length + 1))
    (by
      intro i hi
      apply Finset.mem_filter.mpr
      constructor
      · apply List.mem_toFinset.mpr
        apply (mem_vertices_iff _ _).mpr
        exact (isVertex_append_singleton_iff hu i).mpr (Finset.mem_range.mp hi)
      · simp)
    (by
      intro i _ j _ hij
      simpa using List.append_cancel_left hij)
  simpa only [Finset.card_range] using hcard

/-- The maximum outdegree is at most the width: all children share a generation. -/
theorem maxDegree_le_width (t : PlaneTree) : t.maxDegree ≤ t.width := by
  apply Finset.sup_le
  intro u _
  cases hu : t.fringe? u with
  | none => simp
  | some s =>
    simpa only [Option.map_some, Option.getD_some] using
      (rootDegree_le_generationSize hu).trans (generationSize_le_width t (u.length + 1))

/-- In particular, the degree at the root is bounded by the maximal degree. -/
theorem rootDegree_le_maxDegree (t : PlaneTree) : t.rootDegree ≤ t.maxDegree := by
  unfold maxDegree
  have hroot : [] ∈ t.vertices := (mem_vertices_iff _ _).mpr (isVertex_nil t)
  simpa only [fringe?_nil, Option.map_some, Option.getD_some] using
    (Finset.le_sup (f := fun u => ((t.fringe? u).map rootDegree).getD 0)
      (List.mem_toFinset.mpr hroot))

/-- The degree at any existing vertex is bounded by the maximal degree. -/
theorem degree_le_maxDegree {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) : s.rootDegree ≤ t.maxDegree := by
  unfold maxDegree
  have hmem : u ∈ t.vertices := (mem_vertices_iff _ _).mpr ⟨s, hu⟩
  simpa only [hu, Option.map_some, Option.getD_some] using
    (Finset.le_sup (f := fun v => ((t.fringe? v).map rootDegree).getD 0)
      (List.mem_toFinset.mpr hmem))

@[simp] theorem maxDegree_leaf : leaf.maxDegree = 0 := by
  simp [maxDegree, rootDegree]

end CriticalTrees.PlaneTree
