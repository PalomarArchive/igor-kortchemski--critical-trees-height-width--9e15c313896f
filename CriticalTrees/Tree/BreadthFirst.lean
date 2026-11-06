module

public import CriticalTrees.Tree.Geometry
public import CriticalTrees.Tree.DFS

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Indexes

/-!
# The actual breadth-first queue

The queue contains unprocessed fringe trees. Processing its head removes that
root and appends its ordered children. Its length starts at one; the exploration
walk is the queue length minus one. No width bound is built into this definition.
-/

@[expose] public section

namespace CriticalTrees.PlaneForest

/-- One breadth-first processing step; an exhausted queue stays exhausted. -/
def queueStep : PlaneForest → PlaneForest
  | [] => []
  | t :: ts => ts ++ t.children

@[simp] theorem queueStep_nil : queueStep [] = [] := rfl
@[simp] theorem queueStep_cons (t : PlaneTree) (ts : PlaneForest) :
    queueStep (t :: ts) = ts ++ t.children := rfl

@[simp] theorem size_nil : size ([] : PlaneForest) = 0 := rfl
@[simp] theorem size_cons (t : PlaneTree) (ts : PlaneForest) :
    size (t :: ts) = t.size + size ts := rfl
@[simp] theorem size_append (ts ss : PlaneForest) : size (ts ++ ss) = size ts + size ss := by
  simp [size, List.map_append, List.sum_append]

@[simp] theorem size_eq_zero_iff (ts : PlaneForest) : size ts = 0 ↔ ts = [] := by
  cases ts with
  | nil => simp
  | cons t ts =>
    have ht := PlaneTree.size_pos t
    simp only [size_cons, List.cons_ne_nil, iff_false]
    omega

/-- A processing step consumes exactly one vertex whenever the queue is nonempty. -/
theorem size_queueStep_add_one (t : PlaneTree) (ts : PlaneForest) :
    size (queueStep (t :: ts)) + 1 = size (t :: ts) := by
  have ht := PlaneTree.size_node t.children
  rw [PlaneTree.node_children] at ht
  change t.size = 1 + size t.children at ht
  rw [queueStep_cons, size_append, size_cons]
  omega

/-- The list of fringe trees at their processing times, in breadth-first order. -/
def breadthFirst : PlaneForest → List PlaneTree
  | [] => []
  | t :: ts => t :: breadthFirst (queueStep (t :: ts))
termination_by ts => size ts
decreasing_by
  have h := size_queueStep_add_one t ts
  omega

@[simp] theorem breadthFirst_nil : breadthFirst [] = [] := by rw [breadthFirst]
@[simp] theorem breadthFirst_cons (t : PlaneTree) (ts : PlaneForest) :
    breadthFirst (t :: ts) = t :: breadthFirst (ts ++ t.children) := by
  rw [breadthFirst, queueStep_cons]

/-- Every vertex is processed exactly once. -/
theorem length_breadthFirst (ts : PlaneForest) : (breadthFirst ts).length = size ts := by
  induction ts using breadthFirst.induct with
  | case1 => simp
  | case2 t ts ih =>
    change (breadthFirst (ts ++ t.children)).length = size (ts ++ t.children) at ih
    rw [breadthFirst_cons, List.length_cons, ih]
    exact size_queueStep_add_one t ts

/-- Queue remaining after a given number of actual processing steps. -/
def queueAfter : ℕ → PlaneForest → PlaneForest
  | 0, ts => ts
  | n + 1, ts => queueAfter n (queueStep ts)

@[simp] theorem queueAfter_zero (ts : PlaneForest) : queueAfter 0 ts = ts := rfl
@[simp] theorem queueAfter_succ (n : ℕ) (ts : PlaneForest) :
    queueAfter (n + 1) ts = queueAfter n (queueStep ts) := rfl
@[simp] theorem queueAfter_nil (n : ℕ) : queueAfter n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa using ih

theorem queueAfter_add (m n : ℕ) (ts : PlaneForest) :
    queueAfter (m + n) ts = queueAfter n (queueAfter m ts) := by
  induction m generalizing ts with
  | zero => simp
  | succ m ih => simpa only [Nat.succ_add, queueAfter_succ] using ih (queueStep ts)

/-- Remaining total subtree size decreases by one until exhaustion. -/
theorem size_queueAfter (n : ℕ) (ts : PlaneForest) :
    size (queueAfter n ts) = size ts - n := by
  induction n generalizing ts with
  | zero => simp
  | succ n ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      rw [queueAfter_succ, ih]
      have h := size_queueStep_add_one t ts
      omega

/-- Exactly the total number of vertex-processing steps exhausts the queue. -/
@[simp] theorem queueAfter_size (ts : PlaneForest) : queueAfter (size ts) ts = [] := by
  apply (size_eq_zero_iff _).mp
  rw [size_queueAfter, Nat.sub_self]

/-- Before the total number of vertices has been processed, the queue is nonempty. -/
theorem queueAfter_ne_nil {ts : PlaneForest} {n : ℕ} (hn : n < size ts) :
    queueAfter n ts ≠ [] := by
  intro h
  have hs := size_queueAfter n ts
  rw [h, size_nil] at hs
  omega

/-- Outdegrees read in breadth-first order. -/
def breadthFirstDegrees (ts : PlaneForest) : List ℕ :=
  (breadthFirst ts).map PlaneTree.rootDegree

/-- Integer walk increments associated with the queue. -/
def breadthFirstIncrements (ts : PlaneForest) : List ℤ :=
  (breadthFirstDegrees ts).map (fun (d : ℕ) => (d : ℤ) - 1)

@[simp] theorem length_breadthFirstIncrements (ts : PlaneForest) :
    (breadthFirstIncrements ts).length = size ts := by
  rw [breadthFirstIncrements, List.length_map, breadthFirstDegrees, List.length_map,
    length_breadthFirst]

@[simp] theorem breadthFirstIncrements_cons (t : PlaneTree) (ts : PlaneForest) :
    breadthFirstIncrements (t :: ts) =
      ((t.rootDegree : ℤ) - 1) :: breadthFirstIncrements (ts ++ t.children) := by
  simp only [breadthFirstIncrements, breadthFirstDegrees, breadthFirst_cons, List.map_cons]

/-- Queue length is initial queue length plus the sum of processed increments. -/
theorem queue_length_eq (ts : PlaneForest) (n : ℕ) (hn : n ≤ size ts) :
    ((queueAfter n ts).length : ℤ) =
      (ts.length : ℤ) + ((breadthFirstIncrements ts).take n).sum := by
  induction n generalizing ts with
  | zero => simp
  | succ n ih =>
    cases ts with
    | nil => simp at hn
    | cons t ts =>
      have hs := size_queueStep_add_one t ts
      have hn' : n ≤ size (queueStep (t :: ts)) := by omega
      rw [queueAfter_succ, ih _ hn']
      rw [breadthFirstIncrements_cons, List.take_succ_cons, List.sum_cons]
      have hlen : (queueStep (t :: ts)).length = ts.length + t.rootDegree := by
        simp only [queueStep_cons, List.length_append, PlaneTree.rootDegree]
      rw [hlen]
      change ((ts.length + t.rootDegree : ℕ) : ℤ) +
          ((breadthFirstIncrements (queueStep (t :: ts))).take n).sum =
        ((ts.length + 1 : ℕ) : ℤ) + ((t.rootDegree : ℤ) - 1 +
          ((breadthFirstIncrements (ts ++ t.children)).take n).sum)
      rw [queueStep_cons]
      omega

end CriticalTrees.PlaneForest

namespace CriticalTrees.PlaneTree

/-- The exploration walk in breadth-first order, including its terminal value. -/
def breadthFirstWalk (t : PlaneTree) (n : ℕ) : ℤ :=
  ((PlaneForest.queueAfter n [t]).length : ℤ) - 1

@[simp] theorem breadthFirstWalk_zero (t : PlaneTree) : t.breadthFirstWalk 0 = 0 := by
  simp [breadthFirstWalk]

@[simp] theorem breadthFirstWalk_size (t : PlaneTree) : t.breadthFirstWalk t.size = -1 := by
  have hs : PlaneForest.size [t] = t.size := by simp
  unfold breadthFirstWalk
  rw [← hs, PlaneForest.queueAfter_size]
  rfl

/-- Before the last step the actual queue contains at least one vertex. -/
theorem breadthFirstWalk_nonneg {t : PlaneTree} {n : ℕ} (hn : n < t.size) :
    0 ≤ t.breadthFirstWalk n := by
  have hne : PlaneForest.queueAfter n [t] ≠ [] :=
    PlaneForest.queueAfter_ne_nil (by simpa using hn)
  have hpos : 0 < (PlaneForest.queueAfter n [t]).length := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hne (List.length_eq_zero_iff.mp hz)
  unfold breadthFirstWalk
  omega

/-- The actual queue walk agrees with the partial sum of the BFS degree increments. -/
theorem breadthFirstWalk_eq_sum (t : PlaneTree) (n : ℕ) (hn : n ≤ t.size) :
    t.breadthFirstWalk n = ((PlaneForest.breadthFirstIncrements [t]).take n).sum := by
  have h := PlaneForest.queue_length_eq [t] n (by simpa using hn)
  unfold breadthFirstWalk
  simp only [List.length_singleton, Int.natCast_one] at h
  omega

end CriticalTrees.PlaneTree


namespace CriticalTrees.PlaneTree

/-- Generation `h+1` consists of generation `h` in each ordered child subtree. -/
theorem generationSize_node_succ (ts : List PlaneTree) (h : ℕ) :
    (node ts).generationSize (h + 1) = (ts.map (fun t => t.generationSize h)).sum := by
  simp [generationSize, List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def]
  change (List.ofFn ((fun t : PlaneTree => t.generationSize h) ∘ ts.get)).sum =
    (ts.map (fun t : PlaneTree => t.generationSize h)).sum
  rw [← List.map_ofFn, List.ofFn_get]

end CriticalTrees.PlaneTree

namespace CriticalTrees.PlaneForest

/-- The roots' children, in the order in which the breadth-first queue appends them. -/
def nextGeneration (ts : PlaneForest) : PlaneForest := (ts.map PlaneTree.children).flatten

/-- Number of vertices at depth `h` across all components of a forest. -/
def generationSize (ts : PlaneForest) (h : ℕ) : ℕ :=
  (ts.map (fun t => t.generationSize h)).sum

@[simp] theorem generationSize_zero (ts : PlaneForest) : generationSize ts 0 = ts.length := by
  simp [generationSize]

theorem generationSize_succ (ts : PlaneForest) (h : ℕ) :
    generationSize ts (h + 1) = generationSize (nextGeneration ts) h := by
  have ht (t : PlaneTree) :
      t.generationSize (h + 1) = (t.children.map (fun s => s.generationSize h)).sum := by
    simpa using PlaneTree.generationSize_node_succ t.children h
  simp only [generationSize, nextGeneration, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left (fun t _ => ht t))

/-- Processing all roots currently in the queue leaves exactly their ordered children. -/
theorem queueAfter_length_append (ts ss : PlaneForest) :
    queueAfter ts.length (ts ++ ss) = ss ++ nextGeneration ts := by
  induction ts generalizing ss with
  | nil => simp [nextGeneration]
  | cons t ts ih =>
    simp only [List.length_cons, List.cons_append, queueAfter_succ, queueStep_cons]
    rw [List.append_assoc, ih]
    simp [nextGeneration, List.append_assoc]

@[simp] theorem queueAfter_length (ts : PlaneForest) :
    queueAfter ts.length ts = nextGeneration ts := by
  simpa using queueAfter_length_append ts []

/-- The forest of fringe trees rooted at generation `h`. -/
def frontier : ℕ → PlaneForest → PlaneForest
  | 0, ts => ts
  | h + 1, ts => frontier h (nextGeneration ts)

/-- Number of earlier vertices processed before generation `h` begins. -/
def generationStart : ℕ → PlaneForest → ℕ
  | 0, _ => 0
  | h + 1, ts => ts.length + generationStart h (nextGeneration ts)

/-- At a generation boundary, the actual FIFO queue is that entire generation. -/
theorem queueAfter_generationStart (h : ℕ) (ts : PlaneForest) :
    queueAfter (generationStart h ts) ts = frontier h ts := by
  induction h generalizing ts with
  | zero => rfl
  | succ h ih =>
    simp only [generationStart, frontier, queueAfter_add, queueAfter_length]
    exact ih (nextGeneration ts)

/-- Frontier length counts the vertices of precisely one generation. -/
theorem length_frontier (h : ℕ) (ts : PlaneForest) :
    (frontier h ts).length = generationSize ts h := by
  induction h generalizing ts with
  | zero => simp [frontier]
  | succ h ih =>
    rw [frontier, ih, ← generationSize_succ]

/-- A nonempty generation begins before all vertices have been processed. -/
theorem generationStart_lt_size {h : ℕ} {ts : PlaneForest}
    (hh : generationSize ts h ≠ 0) : generationStart h ts < size ts := by
  have hne : frontier h ts ≠ [] := by
    intro hempty
    have hlen := length_frontier h ts
    rw [hempty, List.length_nil] at hlen
    exact hh hlen.symm
  have hpos : 0 < size (frontier h ts) := by
    have hn : size (frontier h ts) ≠ 0 := by
      intro hz
      exact hne ((size_eq_zero_iff _).mp hz)
    exact Nat.pos_of_ne_zero hn
  have hs := size_queueAfter (generationStart h ts) ts
  rw [queueAfter_generationStart] at hs
  omega

end CriticalTrees.PlaneForest

namespace CriticalTrees.PlaneTree

/-- Greatest queue length before the final processing step. -/
def maxBreadthFirstQueue (t : PlaneTree) : ℕ :=
  (Finset.range t.size).sup (fun i => (PlaneForest.queueAfter i [t]).length)

/-- Greatest nonnegative walk value before the final processing step. -/
def maxBreadthFirstWalk (t : PlaneTree) : ℕ :=
  (Finset.range t.size).sup (fun i => (t.breadthFirstWalk i).toNat)

/-- Each generation appears as the entire queue at its generation boundary. -/
theorem generationSize_le_maxBreadthFirstQueue (t : PlaneTree) (h : ℕ) :
    t.generationSize h ≤ t.maxBreadthFirstQueue := by
  by_cases hh : t.generationSize h = 0
  · rw [hh]
    exact Nat.zero_le _
  · have hh' : PlaneForest.generationSize [t] h ≠ 0 := by
      simpa [PlaneForest.generationSize] using hh
    have hlt := PlaneForest.generationStart_lt_size hh'
    have hindex : PlaneForest.generationStart h [t] < t.size := by simpa using hlt
    have hqueue :
        (PlaneForest.queueAfter (PlaneForest.generationStart h [t]) [t]).length =
          t.generationSize h := by
      rw [PlaneForest.queueAfter_generationStart, PlaneForest.length_frontier]
      simp [PlaneForest.generationSize]
    rw [← hqueue]
    exact Finset.le_sup (f := fun i => (PlaneForest.queueAfter i [t]).length)
      (Finset.mem_range.mpr hindex)

/-- The width is no larger than the largest actual queue length. -/
theorem width_le_maxBreadthFirstQueue (t : PlaneTree) :
    t.width ≤ t.maxBreadthFirstQueue := by
  apply Finset.sup_le
  intro h _
  exact generationSize_le_maxBreadthFirstQueue t h

/-- Before exhaustion, queue length is one plus the nonnegative walk value. -/
theorem queue_length_eq_breadthFirstWalk_add_one {t : PlaneTree} {i : ℕ}
    (hi : i < t.size) :
    (PlaneForest.queueAfter i [t]).length = (t.breadthFirstWalk i).toNat + 1 := by
  have hnonneg := breadthFirstWalk_nonneg hi
  have hcast := Int.toNat_of_nonneg hnonneg
  unfold breadthFirstWalk at *
  omega

/-- The corrected deterministic BFS width estimate; source `eq:width` omits `+1`. -/
theorem width_le_maxBreadthFirstWalk_add_one (t : PlaneTree) :
    t.width ≤ t.maxBreadthFirstWalk + 1 := by
  apply (width_le_maxBreadthFirstQueue t).trans
  apply Finset.sup_le
  intro i hi
  rw [queue_length_eq_breadthFirstWalk_add_one (Finset.mem_range.mp hi)]
  exact Nat.add_le_add_right
    (Finset.le_sup (f := fun j => (t.breadthFirstWalk j).toNat) hi) 1

/-- The complete corrected width sandwich used in both main width proofs. -/
theorem maxDegree_le_width_le_breadthFirst (t : PlaneTree) :
    t.maxDegree ≤ t.width ∧ t.width ≤ t.maxBreadthFirstWalk + 1 :=
  ⟨maxDegree_le_width t, width_le_maxBreadthFirstWalk_add_one t⟩

end CriticalTrees.PlaneTree


namespace CriticalTrees.PlaneForest

@[simp] theorem length_breadthFirstDegrees (ts : PlaneForest) :
    (breadthFirstDegrees ts).length = size ts := by
  rw [breadthFirstDegrees, List.length_map, length_breadthFirst]

end CriticalTrees.PlaneForest

namespace CriticalTrees.PlaneTree

/-- The queue walk has precisely the degree-minus-one increments of BFS order. -/
theorem breadthFirstWalk_succ (t : PlaneTree) (n : ℕ) (hn : n < t.size) :
    t.breadthFirstWalk (n + 1) = t.breadthFirstWalk n +
      (PlaneForest.breadthFirstIncrements [t])[n]'(by
        simpa only [PlaneForest.length_breadthFirstIncrements, PlaneForest.size_cons,
          PlaneForest.size_nil, Nat.add_zero] using hn) := by
  rw [breadthFirstWalk_eq_sum t (n + 1) (by omega),
    breadthFirstWalk_eq_sum t n (Nat.le_of_lt hn)]
  exact List.sum_take_succ _ n (by
    simpa only [PlaneForest.length_breadthFirstIncrements, PlaneForest.size_cons,
      PlaneForest.size_nil, Nat.add_zero] using hn)

/-- Equivalent degree form of the source exploration recurrence. -/
theorem breadthFirstWalk_succ_degree (t : PlaneTree) (n : ℕ) (hn : n < t.size) :
    t.breadthFirstWalk (n + 1) = t.breadthFirstWalk n +
      ((PlaneForest.breadthFirstDegrees [t])[n]'(by
        simpa only [PlaneForest.length_breadthFirstDegrees, PlaneForest.size_cons,
          PlaneForest.size_nil, Nat.add_zero] using hn) : ℤ) - 1 := by
  rw [breadthFirstWalk_succ t n hn]
  simp only [PlaneForest.breadthFirstIncrements, List.getElem_map]
  omega

@[simp] theorem maxBreadthFirstWalk_leaf : leaf.maxBreadthFirstWalk = 0 := by
  simp [maxBreadthFirstWalk]

/-- The isolated root formally refutes the unshifted upper bound printed in `eq:width`. -/
theorem source_width_bound_fails : ¬ leaf.width ≤ leaf.maxBreadthFirstWalk := by
  simp

end CriticalTrees.PlaneTree

namespace CriticalTrees.PlaneForest

/-- Each initially queued tree contributes one net downward increment. -/
theorem sum_breadthFirstIncrements (ts : PlaneForest) :
    (breadthFirstIncrements ts).sum = -(ts.length : ℤ) := by
  have h := queue_length_eq ts (size ts) le_rfl
  rw [queueAfter_size] at h
  have htake : (breadthFirstIncrements ts).take (size ts) = breadthFirstIncrements ts := by
    rw [← length_breadthFirstIncrements ts, List.take_length]
  rw [htake] at h
  simp only [List.length_nil, Int.natCast_zero] at h
  omega

/-- The BFS walk has no downward increment smaller than `-1`. -/
theorem neg_one_le_breadthFirstIncrement {ts : PlaneForest} {x : ℤ}
    (hx : x ∈ breadthFirstIncrements ts) : -1 ≤ x := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  omega

end CriticalTrees.PlaneForest

namespace CriticalTrees.PlaneTree

/-- The degree sequence in BFS order has the same terminal walk value as DFS. -/
theorem sum_breadthFirstIncrements (t : PlaneTree) :
    (PlaneForest.breadthFirstIncrements [t]).sum = -1 := by
  simpa only [List.length_singleton, Int.natCast_one] using
    PlaneForest.sum_breadthFirstIncrements [t]

/-- Before the terminal increment, the BFS partial sum is nonnegative. -/
theorem sum_take_breadthFirstIncrements_nonneg (t : PlaneTree) {i : ℕ}
    (hi : i < t.size) :
    0 ≤ ((PlaneForest.breadthFirstIncrements [t]).take i).sum := by
  rw [← breadthFirstWalk_eq_sum t i (Nat.le_of_lt hi)]
  exact breadthFirstWalk_nonneg hi

/-- The queue walk is everywhere at least its terminal value, including after exhaustion. -/
theorem neg_one_le_breadthFirstWalk (t : PlaneTree) (i : ℕ) :
    -1 ≤ t.breadthFirstWalk i := by
  unfold breadthFirstWalk
  omega

end CriticalTrees.PlaneTree
