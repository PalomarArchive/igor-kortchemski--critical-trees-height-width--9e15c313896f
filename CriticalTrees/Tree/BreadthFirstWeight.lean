module

public import CriticalTrees.Tree.BreadthFirstDecode
public import CriticalTrees.Tree.WalkWeight

/-!
# Degree-product weights under breadth-first coding

The genuine FIFO traversal preserves the product of offspring masses, with one
factor per processed vertex. Together with the proved BFS excursion bijection,
this gives event-weight transport, not just equality of total normalizers.
No probability normalization or criticality assumption is needed here.
-/

@[expose] public section

namespace CriticalTrees

open scoped ENNReal

namespace PlaneForest

/-- The FIFO degree word has exactly the product weight of the original forest. -/
theorem prod_breadthFirstDegrees (p : ℕ → ℝ≥0∞) (ts : PlaneForest) :
    ((breadthFirstDegrees ts).map p).prod = (ts.map (PlaneTree.weight p)).prod := by
  induction ts using breadthFirst.induct with
  | case1 => simp [breadthFirstDegrees]
  | case2 t ts ih =>
    change ((breadthFirstDegrees (ts ++ t.children)).map p).prod =
      ((ts ++ t.children).map (PlaneTree.weight p)).prod at ih
    simp only [breadthFirstDegrees_cons, List.map_cons, List.prod_cons]
    rw [ih]
    simp only [List.map_append, List.prod_append]
    have hw : PlaneTree.weight p t =
        p t.rootDegree * (t.children.map (PlaneTree.weight p)).prod := by
      have h := PlaneTree.weight_node p t.children
      rw [PlaneTree.node_children] at h
      exact h
    rw [hw, mul_comm ((ts.map (PlaneTree.weight p)).prod)
      ((t.children.map (PlaneTree.weight p)).prod), mul_assoc]

end PlaneForest

namespace PlaneTree

@[simp] theorem length_breadthFirstIncrements (t : PlaneTree) :
    (PlaneForest.breadthFirstIncrements [t]).length = t.size := by
  rw [PlaneForest.length_breadthFirstIncrements, PlaneForest.size_cons,
    PlaneForest.size_nil, Nat.add_zero]

/-- One offspring-mass factor for each BFS-processed vertex. -/
theorem prod_breadthFirstDegrees (p : ℕ → ℝ≥0∞) (t : PlaneTree) :
    ((PlaneForest.breadthFirstDegrees [t]).map p).prod = weight p t := by
  simpa only [List.map_singleton, List.prod_singleton] using
    PlaneForest.prod_breadthFirstDegrees p [t]

/-- The BFS walk weight is the same genuine tree weight as the DFS walk weight. -/
theorem walkWeight_breadthFirstIncrements (p : ℕ → ℝ≥0∞) (t : PlaneTree) :
    walkWeight p (PlaneForest.breadthFirstIncrements [t]) = weight p t := by
  have h : (fun a : ℤ => p (a + 1).toNat) ∘ (fun (d : ℕ) => (d : ℤ) - 1) = p := by
    funext d
    simp
  rw [walkWeight, PlaneForest.breadthFirstIncrements, List.map_map, h]
  exact prod_breadthFirstDegrees p t

/-- Event-weight transport through the exact BFS excursion bijection. -/
theorem tsum_weight_breadthFirst_event (p : ℕ → ℝ≥0∞) (A : Set (List ℤ)) :
    (∑' t : PlaneTree,
      Set.indicator {t | PlaneForest.breadthFirstIncrements [t] ∈ A} (weight p) t) =
    ∑' xs : List ℤ,
      Set.indicator {xs | IsTreeExcursion xs ∧ xs ∈ A} (walkWeight p) xs := by
  classical
  have hrange : Function.support
      (Set.indicator {xs | IsTreeExcursion xs ∧ xs ∈ A} (walkWeight p)) ⊆
        Set.range (fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) := by
    intro xs hx
    by_contra hr
    apply hx
    have hx' : xs ∉ {xs | IsTreeExcursion xs ∧ xs ∈ A} := fun h =>
      hr (by
        obtain ⟨t, ht, _⟩ := (isTreeExcursion_iff_existsUnique_breadthFirst xs).mp h.1
        exact ⟨t, ht⟩)
    exact Set.indicator_of_notMem hx' _
  rw [← breadthFirstIncrements_injective.tsum_eq hrange]
  refine tsum_congr fun t => ?_
  by_cases ht : PlaneForest.breadthFirstIncrements [t] ∈ A
  · have hpre : t ∈ {t | PlaneForest.breadthFirstIncrements [t] ∈ A} := ht
    have hmem : PlaneForest.breadthFirstIncrements [t] ∈
        {xs | IsTreeExcursion xs ∧ xs ∈ A} := ⟨isTreeExcursion_breadthFirstIncrements t, ht⟩
    rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hmem, walkWeight_breadthFirstIncrements]
  · have hpre : t ∉ {t | PlaneForest.breadthFirstIncrements [t] ∈ A} := ht
    have hmem : PlaneForest.breadthFirstIncrements [t] ∉
        {xs | IsTreeExcursion xs ∧ xs ∈ A} := fun h => ht h.2
    rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hmem]

/-- The event-weight correspondence respects the tree-size/word-length condition. -/
theorem tsum_weight_size_breadthFirst_event (p : ℕ → ℝ≥0∞) (n : ℕ)
    (A : Set (List ℤ)) :
    (∑' t : PlaneTree,
      Set.indicator {t | t.size = n ∧ PlaneForest.breadthFirstIncrements [t] ∈ A} (weight p) t) =
    ∑' xs : List ℤ,
      Set.indicator {xs | IsTreeExcursion xs ∧ xs.length = n ∧ xs ∈ A} (walkWeight p) xs := by
  simpa only [Set.mem_ofPred_eq, length_breadthFirstIncrements] using
    tsum_weight_breadthFirst_event p {xs | xs.length = n ∧ xs ∈ A}

end PlaneTree
end CriticalTrees
