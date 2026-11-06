module

public import CriticalTrees.Cauchy.MarkedForestHeight
public import CriticalTrees.Walk.Path

/-! # Le Gall's height formula at the actual DFS enumeration indices

The root is index zero; path prefixes include both endpoints. Suffix minima are
weak: the walk can return to its starting level inside a fringe subtree.
-/

@[expose] public section
namespace CriticalTrees.PlaneTree

private theorem length_vertexBlocks (ts : PlaneForest) (offset : ℕ) :
    ((ts.mapIdx (fun i s => s.vertices.map (fun v => (i + offset) :: v))).flatten).length =
      PlaneForest.size ts := by
  rw [List.length_flatten, PlaneForest.size]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_mapIdx, List.length_map, length_vertices]

/-- The word strictly before a vertex and the vertices strictly before it have
exactly the same length. This also identifies its actual DFS position. -/
theorem vertices_split_beforeWord {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    ∃ vs ws, t.vertices = vs ++ v :: ws ∧ vs.length = (t.beforeWord v).length := by
  induction v generalizing t with
  | nil =>
    refine ⟨[], t.vertices.tail, ?_, rfl⟩
    cases t with | node ts => simp
  | cons i v ih =>
    obtain ⟨s, hs⟩ := hv
    cases hc : t.children[i]? with
    | none => simp [hc] at hs
    | some a =>
      have ha : a.IsVertex v := ⟨s, by simpa [hc] using hs⟩
      obtain ⟨vs, ws, hva, hlen⟩ := ih ha
      have hi : i < t.children.length := (List.getElem?_eq_some_iff.mp hc).1
      have he : t.children = t.children.take i ++ a :: t.children.drop (i + 1) := by
        have hh := List.take_append_drop (i + 1) t.children
        rw [List.take_succ_eq_append_getElem hi] at hh
        have hget : t.children[i] = a := by simpa [hi] using hc
        simpa [hget, List.append_assoc] using hh.symm
      let left := ((t.children.take i).mapIdx
        (fun j s => s.vertices.map (fun u => j :: u))).flatten
      let right := ((t.children.drop (i + 1)).mapIdx
        (fun j s => s.vertices.map (fun u => (j + 1 + i) :: u))).flatten
      have hblocks : (t.children.mapIdx (fun j s => s.vertices.map (fun u => j :: u))).flatten =
          left ++ a.vertices.map (fun u => i :: u) ++ right := by
        conv_lhs => rw [he]
        simp only [List.mapIdx_append, List.flatten_append, List.mapIdx_cons,
          List.flatten_cons, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), zero_add]
        simp only [left, right, List.append_assoc]
      have ht : t.vertices = [] ::
          (left ++ a.vertices.map (fun u => i :: u) ++ right) := by
        rw [← node_children t, vertices_node, hblocks]
      refine ⟨[] :: (left ++ vs.map (fun u => i :: u)),
        ws.map (fun u => i :: u) ++ right, ?_, ?_⟩
      · rw [ht, hva]
        simp [List.map_append, List.append_assoc]
      · have hleft : left.length = PlaneForest.size (t.children.take i) := by
          simpa only [left, Nat.add_zero] using length_vertexBlocks (t.children.take i) 0
        simp [beforeWord, hc, List.length_append, hleft, hlen, Nat.add_assoc]

/-- The actual DFS enumeration index of any valid address. -/
theorem beforeWord_length_eq_idxOf {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    (t.beforeWord v).length = t.vertices.idxOf v := by
  obtain ⟨vs, ws, he, hlen⟩ := vertices_split_beforeWord hv
  have hh : t.vertices[(t.beforeWord v).length]? = some v := by
    rw [← hlen, he]
    simp
  obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp hh
  have heq := (nodup_vertices t).idxOf_getElem _ hb
  rw [hget] at heq
  exact heq.symm

/-- Le Gall's formula for every valid address, at its actual DFS index. -/
theorem length_eq_card_suffixMinimumIndices {t : PlaneTree} {v : List ℕ}
    (hv : t.IsVertex v) :
    v.length = (suffixMinimumIndices t.increments (t.vertices.idxOf v)).card := by
  obtain ⟨s, hs⟩ := hv
  have hsplit := increments_split_at_vertex hs
  have htake : t.increments.take (t.beforeWord v).length = t.beforeWord v := by
    rw [hsplit, List.take_append_of_le_length (by simp), List.take_left]
  have hcongr := suffixMinimumIndices_congr_take
    (xs := t.increments) (ys := t.beforeWord v) (j := (t.beforeWord v).length)
    (by simpa using htake)
  rw [← beforeWord_length_eq_idxOf ⟨s, hs⟩, hcongr]
  exact length_eq_card_suffixMinimumIndices_beforeWord ⟨s, hs⟩

/-- Le Gall's lexicographic height formula, with the existing DFS enumeration. -/
theorem length_vertices_getElem_eq_card_suffixMinimumIndices (t : PlaneTree)
    {j : ℕ} (hj : j < t.vertices.length) :
    t.vertices[j].length = (suffixMinimumIndices t.increments j).card := by
  have hv := (mem_vertices_iff t t.vertices[j]).mp (List.getElem_mem hj)
  have hh := length_eq_card_suffixMinimumIndices hv
  rwa [(nodup_vertices t).idxOf_getElem _ hj] at hh

/-- The same formula expressed directly in coordinates of the endpoint-inclusive
Łukasiewicz path `dfsPath`. The integer prefix-sum and path versions coincide. -/
theorem length_vertices_getElem_eq_card_dfsPath (t : PlaneTree)
    {j : ℕ} (hj : j < t.vertices.length) :
    t.vertices[j].length = ((Finset.range j).filter (fun i =>
      ∀ k, i ≤ k → k ≤ j → t.dfsPath[i]! ≤ t.dfsPath[k]!)).card := by
  classical
  rw [length_vertices_getElem_eq_card_suffixMinimumIndices t hj]
  congr 1
  ext i
  simp only [suffixMinimumIndices, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right (fun hi => ?_)
  have hpath : ∀ k ≤ j, t.dfsPath[k]! = (t.increments.take k).sum := by
    intro k hk
    have hkn : k < t.increments.length + 1 := by
      simp only [length_vertices] at hj
      simp only [length_increments]
      omega
    have hkpath : k < t.dfsPath.length := by simpa only [length_dfsPath, length_increments] using hkn
    rw [getElem!_pos t.dfsPath k hkpath]
    exact cumulativePath_getElem _ k hkn
  constructor <;> intro hm k hik hkj
  · rw [hpath i (by omega), hpath k hkj]
    exact hm k hik hkj
  · have hh := hm k hik hkj
    rwa [hpath i (by omega), hpath k hkj] at hh

end CriticalTrees.PlaneTree
