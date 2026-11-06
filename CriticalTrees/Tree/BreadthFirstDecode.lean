module

public import CriticalTrees.Tree.BreadthFirst
public import CriticalTrees.Tree.Excursion

/-!
# Reconstruction from breadth-first degree words

Read the degree word from right to left. The decoded suffix is the queue
immediately after the next vertex was processed. Its last `d` trees are that
vertex's ordered children, while earlier queued roots remain in front of them.
This differs from the DFS decoder, which takes its children from the front.
The suffix-deficit existence proof follows the elementary method in the DFS
excursion module; see THIRD_PARTY_NOTICES.md for that module's provenance.
-/

@[expose] public section

namespace CriticalTrees.PlaneForest

@[simp] theorem breadthFirstDegrees_cons (t : PlaneTree) (ts : PlaneForest) :
    breadthFirstDegrees (t :: ts) = t.rootDegree :: breadthFirstDegrees (ts ++ t.children) := by
  simp only [breadthFirstDegrees, breadthFirst_cons, List.map_cons]

/-- Decode a FIFO degree word, rejecting a request for more children than remain. -/
def ofBreadthFirstDegrees? : List ℕ → Option PlaneForest
  | [] => some []
  | d :: ds => (ofBreadthFirstDegrees? ds).bind fun ts =>
      if d ≤ ts.length then
        some (PlaneTree.node (ts.drop (ts.length - d)) :: ts.take (ts.length - d))
      else none

@[simp] theorem ofBreadthFirstDegrees?_nil : ofBreadthFirstDegrees? [] = some [] := rfl

theorem ofBreadthFirstDegrees?_cons (d : ℕ) (ds : List ℕ) :
    ofBreadthFirstDegrees? (d :: ds) = (ofBreadthFirstDegrees? ds).bind (fun ts =>
      if d ≤ ts.length then
        some (PlaneTree.node (ts.drop (ts.length - d)) :: ts.take (ts.length - d))
      else none) := rfl

/-- Parsing the actual FIFO degree word reconstructs the initial ordered queue. -/
@[simp] theorem ofBreadthFirstDegrees?_breadthFirstDegrees (ts : PlaneForest) :
    ofBreadthFirstDegrees? (breadthFirstDegrees ts) = some ts := by
  induction ts using breadthFirst.induct with
  | case1 => simp [breadthFirstDegrees]
  | case2 t ts ih =>
    change ofBreadthFirstDegrees? (breadthFirstDegrees (ts ++ t.children)) =
      some (ts ++ t.children) at ih
    rw [breadthFirstDegrees_cons, ofBreadthFirstDegrees?_cons, ih, Option.bind_some]
    have hd : t.rootDegree ≤ (ts ++ t.children).length := by
      simp only [PlaneTree.rootDegree, List.length_append]
      omega
    have hsub : (ts ++ t.children).length - t.rootDegree = ts.length := by
      simp [PlaneTree.rootDegree]
    rw [ite_eq_left hd, hsub, List.drop_left, List.take_left, PlaneTree.node_children]

/-- A successful reverse parse reproduces exactly the original FIFO degree word. -/
theorem breadthFirstDegrees_of_ofBreadthFirstDegrees?_eq_some
    {ds : List ℕ} {ts : PlaneForest} (h : ofBreadthFirstDegrees? ds = some ts) :
    breadthFirstDegrees ts = ds := by
  induction ds generalizing ts with
  | nil =>
    have ht : ts = [] := by simpa using h.symm
    simp [ht, breadthFirstDegrees]
  | cons d ds ih =>
    rw [ofBreadthFirstDegrees?_cons, Option.bind_eq_some_iff] at h
    obtain ⟨ss, hs, h⟩ := h
    split at h
    next hd =>
      have ht : PlaneTree.node (ss.drop (ss.length - d)) :: ss.take (ss.length - d) = ts := by
        simpa using h
      have hlen : (ss.drop (ss.length - d)).length = d := by
        rw [List.length_drop]
        omega
      rw [← ht, breadthFirstDegrees_cons, PlaneTree.rootDegree_node,
        PlaneTree.children_node, hlen, List.take_append_drop, ih hs]
    next => simp at h

/-- Exact reconstruction identities, with failure explicit for invalid words. -/
theorem ofBreadthFirstDegrees?_eq_some_iff {ds : List ℕ} {ts : PlaneForest} :
    ofBreadthFirstDegrees? ds = some ts ↔ breadthFirstDegrees ts = ds := by
  constructor
  · exact breadthFirstDegrees_of_ofBreadthFirstDegrees?_eq_some
  · intro h
    rw [← h, ofBreadthFirstDegrees?_breadthFirstDegrees]

theorem breadthFirstDegrees_injective : Function.Injective breadthFirstDegrees := by
  intro ts ss h
  have he := congrArg ofBreadthFirstDegrees? h
  simpa using he

/-- Root count is the deficit between the word's length and total outdegree. -/
theorem length_add_sum_breadthFirstDegrees (ts : PlaneForest) :
    ts.length + (breadthFirstDegrees ts).sum = (breadthFirstDegrees ts).length := by
  induction ts using breadthFirst.induct with
  | case1 => simp [breadthFirstDegrees]
  | case2 t ts ih =>
    change (ts ++ t.children).length + (breadthFirstDegrees (ts ++ t.children)).sum =
      (breadthFirstDegrees (ts ++ t.children)).length at ih
    simp only [breadthFirstDegrees_cons, List.sum_cons, List.length_cons]
    have hlen : (ts ++ t.children).length = ts.length + t.rootDegree := by
      simp only [List.length_append, PlaneTree.rootDegree]
    rw [hlen] at ih
    omega

theorem length_add_sum_of_ofBreadthFirstDegrees?_eq_some {ds : List ℕ} {ts : PlaneForest}
    (h : ofBreadthFirstDegrees? ds = some ts) : ts.length + ds.sum = ds.length := by
  rw [← breadthFirstDegrees_of_ofBreadthFirstDegrees?_eq_some h]
  exact length_add_sum_breadthFirstDegrees ts

end CriticalTrees.PlaneForest

namespace CriticalTrees.PlaneTree

/-- Decode one BFS tree, rejecting forest words with a different number of roots. -/
def ofBreadthFirstDegrees? (ds : List ℕ) : Option PlaneTree :=
  match PlaneForest.ofBreadthFirstDegrees? ds with
  | some [t] => some t
  | _ => none

theorem ofBreadthFirstDegrees?_eq_some_iff_forest {ds : List ℕ} {t : PlaneTree} :
    ofBreadthFirstDegrees? ds = some t ↔
      PlaneForest.ofBreadthFirstDegrees? ds = some [t] := by
  cases h : PlaneForest.ofBreadthFirstDegrees? ds with
  | none => simp [ofBreadthFirstDegrees?, h]
  | some ts =>
    cases ts with
    | nil => simp [ofBreadthFirstDegrees?, h]
    | cons s ts => cases ts <;> simp [ofBreadthFirstDegrees?, h]

theorem ofBreadthFirstDegrees?_eq_some_iff {ds : List ℕ} {t : PlaneTree} :
    ofBreadthFirstDegrees? ds = some t ↔ PlaneForest.breadthFirstDegrees [t] = ds := by
  rw [ofBreadthFirstDegrees?_eq_some_iff_forest, PlaneForest.ofBreadthFirstDegrees?_eq_some_iff]

@[simp] theorem ofBreadthFirstDegrees?_breadthFirstDegrees (t : PlaneTree) :
    ofBreadthFirstDegrees? (PlaneForest.breadthFirstDegrees [t]) = some t :=
  ofBreadthFirstDegrees?_eq_some_iff.mpr rfl

theorem breadthFirstDegrees_injective :
    Function.Injective (fun t : PlaneTree => PlaneForest.breadthFirstDegrees [t]) := by
  intro s t h
  simpa using PlaneForest.breadthFirstDegrees_injective h

/-- Decode integer BFS increments only after checking the skip-free lower bound. -/
def ofBreadthFirstIncrements? (xs : List ℤ) : Option PlaneTree :=
  if ∀ x ∈ xs, -1 ≤ x then
    ofBreadthFirstDegrees? (xs.map (fun (x : ℤ) => (x + 1).toNat))
  else none

private theorem map_toNat_add_one_breadthFirstIncrements (t : PlaneTree) :
    (PlaneForest.breadthFirstIncrements [t]).map (fun (x : ℤ) => (x + 1).toNat) =
      PlaneForest.breadthFirstDegrees [t] := by
  simp only [PlaneForest.breadthFirstIncrements, List.map_map, Function.comp_def,
    Int.sub_add_cancel, Int.toNat_natCast]
  exact List.map_id _

private theorem map_breadthFirst_degree_increments (xs : List ℤ)
    (h : ∀ x ∈ xs, -1 ≤ x) :
    (xs.map (fun (x : ℤ) => (x + 1).toNat)).map (fun (d : ℕ) => (d : ℤ) - 1) = xs := by
  rw [List.map_map]
  change xs.map (fun (x : ℤ) => ((x + 1).toNat : ℤ) - 1) = xs
  calc
    _ = xs.map (fun (x : ℤ) => x) := by
      apply List.map_congr_left
      intro x hx
      have hx' : 0 ≤ x + 1 := by have := h x hx; omega
      rw [Int.toNat_of_nonneg hx']
      omega
    _ = xs := List.map_id xs

/-- The actual BFS encoder produces a skip-free excursion of total sum `-1`. -/
theorem isTreeExcursion_breadthFirstIncrements (t : PlaneTree) :
    IsTreeExcursion (PlaneForest.breadthFirstIncrements [t]) := by
  refine ⟨fun _ hx => PlaneForest.neg_one_le_breadthFirstIncrement hx,
    sum_breadthFirstIncrements t, ?_⟩
  intro i hi
  exact sum_take_breadthFirstIncrements_nonneg t (by
    simpa only [PlaneForest.length_breadthFirstIncrements, PlaneForest.size_cons,
      PlaneForest.size_nil, Nat.add_zero] using hi)

@[simp] theorem ofBreadthFirstIncrements?_breadthFirstIncrements (t : PlaneTree) :
    ofBreadthFirstIncrements? (PlaneForest.breadthFirstIncrements [t]) = some t := by
  rw [ofBreadthFirstIncrements?,
    ite_eq_left (fun _ hx => PlaneForest.neg_one_le_breadthFirstIncrement hx),
    map_toNat_add_one_breadthFirstIncrements, ofBreadthFirstDegrees?_breadthFirstDegrees]

theorem breadthFirstIncrements_of_ofBreadthFirstIncrements?_eq_some
    {xs : List ℤ} {t : PlaneTree} (h : ofBreadthFirstIncrements? xs = some t) :
    PlaneForest.breadthFirstIncrements [t] = xs := by
  by_cases hb : ∀ x ∈ xs, -1 ≤ x
  · rw [ofBreadthFirstIncrements?, ite_eq_left hb] at h
    have hd := ofBreadthFirstDegrees?_eq_some_iff.mp h
    rw [PlaneForest.breadthFirstIncrements, hd]
    exact map_breadthFirst_degree_increments xs hb
  · simp [ofBreadthFirstIncrements?, hb] at h

theorem ofBreadthFirstIncrements?_eq_some_iff {xs : List ℤ} {t : PlaneTree} :
    ofBreadthFirstIncrements? xs = some t ↔ PlaneForest.breadthFirstIncrements [t] = xs := by
  constructor
  · exact breadthFirstIncrements_of_ofBreadthFirstIncrements?_eq_some
  · intro h
    rw [← h, ofBreadthFirstIncrements?_breadthFirstIncrements]

theorem breadthFirstIncrements_injective :
    Function.Injective (fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) := by
  intro s t h
  have he := congrArg ofBreadthFirstIncrements? h
  simp only [ofBreadthFirstIncrements?_breadthFirstIncrements] at he
  exact Option.some.inj he

private def BFSGoodSuffix (ds : List ℕ) : Prop :=
  ∀ i < ds.length, (ds.drop i).sum < (ds.drop i).length

private theorem exists_ofBreadthFirstDegrees?_eq_some_of_goodSuffix (ds : List ℕ) :
    BFSGoodSuffix ds → ∃ ts, PlaneForest.ofBreadthFirstDegrees? ds = some ts := by
  induction ds with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons d ds ih =>
    intro h
    have ht : BFSGoodSuffix ds := by
      intro i hi
      simpa only [List.drop_succ_cons] using h (i + 1) (by simpa using Nat.succ_lt_succ hi)
    obtain ⟨ts, hts⟩ := ih ht
    have hcount := PlaneForest.length_add_sum_of_ofBreadthFirstDegrees?_eq_some hts
    have hzero : d + ds.sum < ds.length + 1 := by
      simpa only [List.drop_zero, List.sum_cons, List.length_cons] using h 0 (by simp)
    have hd : d ≤ ts.length := by omega
    refine ⟨node (ts.drop (ts.length - d)) :: ts.take (ts.length - d), ?_⟩
    rw [PlaneForest.ofBreadthFirstDegrees?_cons, hts, Option.bind_some, ite_eq_left hd]

private theorem sum_map_toNat_add_one_bfs (xs : List ℤ) :
    (∀ x ∈ xs, -1 ≤ x) →
    ((xs.map (fun (x : ℤ) => (x + 1).toNat)).sum : ℤ) = xs.sum + (xs.length : ℤ) := by
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    have hx : 0 ≤ x + 1 := by have := h x (by simp); omega
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.toNat_of_nonneg hx]
    omega

private theorem bfsGoodSuffix_of_isTreeExcursion {xs : List ℤ} (h : IsTreeExcursion xs) :
    BFSGoodSuffix (xs.map (fun (x : ℤ) => (x + 1).toNat)) := by
  intro i hi
  have hi' : i < xs.length := by simpa only [List.length_map] using hi
  have hp := h.2.2 i hi'
  have hsplit := List.sum_take_add_sum_drop xs i
  have htotal := h.2.1
  have hsuffix : (xs.drop i).sum ≤ -1 := by omega
  have hcast := sum_map_toNat_add_one_bfs (xs.drop i)
    (fun x hx => h.1 x (List.mem_of_mem_drop hx))
  simp only [← List.map_drop, List.length_map]
  omega

/-- Every discrete tree excursion is the BFS code of a finite plane tree. -/
theorem exists_ofBreadthFirstIncrements?_eq_some (xs : List ℤ) (h : IsTreeExcursion xs) :
    ∃ t, ofBreadthFirstIncrements? xs = some t := by
  let ds := xs.map (fun (x : ℤ) => (x + 1).toNat)
  obtain ⟨ts, hts⟩ := exists_ofBreadthFirstDegrees?_eq_some_of_goodSuffix ds
    (bfsGoodSuffix_of_isTreeExcursion h)
  have hcount := PlaneForest.length_add_sum_of_ofBreadthFirstDegrees?_eq_some hts
  have hsum := sum_map_toNat_add_one_bfs xs h.1
  change (ds.sum : ℤ) = xs.sum + (xs.length : ℤ) at hsum
  have hlen : ds.length = xs.length := by simp [ds]
  have htotal := h.2.1
  have hsingle : ts.length = 1 := by omega
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hsingle
  refine ⟨t, ?_⟩
  rw [ofBreadthFirstIncrements?, ite_eq_left h.1]
  exact ofBreadthFirstDegrees?_eq_some_iff_forest.mpr hts

/-- BFS coding is a bijection between finite plane trees and discrete tree excursions. -/
theorem isTreeExcursion_iff_existsUnique_breadthFirst (xs : List ℤ) :
    IsTreeExcursion xs ↔ ∃! t : PlaneTree, PlaneForest.breadthFirstIncrements [t] = xs := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_ofBreadthFirstIncrements?_eq_some xs h
    have hcode := breadthFirstIncrements_of_ofBreadthFirstIncrements?_eq_some ht
    refine ⟨t, hcode, ?_⟩
    intro s hs
    exact breadthFirstIncrements_injective (hs.trans hcode.symm)
  · rintro ⟨t, ht, _⟩
    rw [← ht]
    exact isTreeExcursion_breadthFirstIncrements t

end CriticalTrees.PlaneTree
