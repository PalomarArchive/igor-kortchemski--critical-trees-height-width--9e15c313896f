module

public import CriticalTrees.Tree.SideForests
public import CriticalTrees.Law.Conditioned

/-! # Reversing all sibling orders

The product weight is invariant for arbitrary offspring masses, without any
probabilistic or uniqueness assumption. Side heights are transported along the
reflected address; selecting the hub additionally requires uniqueness.
-/

@[expose] public section
open scoped ENNReal
namespace CriticalTrees.PlaneTree

/-- Reverse the child order at every vertex. -/
def mirror : PlaneTree → PlaneTree := fold (fun ts => node ts.reverse)

@[simp] theorem mirror_node (ts : PlaneForest) :
    (node ts).mirror = node ((ts.map mirror).reverse) := by simp [mirror]

@[simp] theorem children_mirror (t : PlaneTree) :
    t.mirror.children = (t.children.map mirror).reverse := by
  cases t with | node ts => simp

@[simp] theorem mirror_mirror (t : PlaneTree) : t.mirror.mirror = t := by
  induction t with
  | node ts ih =>
    simp only [mirror_node, List.map_reverse, List.reverse_reverse, List.map_map]
    have he : ts.map (mirror ∘ mirror) = ts := by
      calc
        _ = ts.map id := List.map_congr_left (fun s hs => ih s hs)
        _ = ts := List.map_id ts
    rw [he]

@[simp] theorem size_mirror (t : PlaneTree) : t.mirror.size = t.size := by
  induction t with
  | node ts ih =>
    simp only [mirror_node, size_node, List.map_reverse, List.sum_reverse, List.map_map]
    congr 1
    congr 1
    exact List.map_congr_left (fun s hs => ih s hs)

@[simp] theorem rootDegree_mirror (t : PlaneTree) : t.mirror.rootDegree = t.rootDegree := by
  simp [rootDegree]

/-- Product weights are preserved, for every choice of offspring masses. -/
@[simp] theorem weight_mirror (p : ℕ → ℝ≥0∞) (t : PlaneTree) :
    t.mirror.weight p = t.weight p := by
  induction t with
  | node ts ih =>
    simp only [mirror_node, weight_node, List.length_reverse, List.length_map,
      List.map_reverse, List.prod_reverse, List.map_map]
    congr 1
    congr 1
    exact List.map_congr_left (fun s hs => ih s hs)

@[simp] theorem forestHeight_reverse (ts : PlaneForest) :
    PlaneForest.height ts.reverse = PlaneForest.height ts := by
  apply Nat.le_antisymm <;> apply (PlaneForest.height_le_iff _ _).mpr
  · intro t ht; exact PlaneForest.le_height (List.mem_reverse.mp ht)
  · intro t ht; exact PlaneForest.le_height (List.mem_reverse.mpr ht)

@[simp] theorem height_mirror (t : PlaneTree) : t.mirror.height = t.height := by
  induction t with
  | node ts ih =>
    have hh : PlaneForest.height (ts.map mirror) = PlaneForest.height ts := by
      induction ts with
      | nil => simp
      | cons a ts ihlist =>
        simp only [List.map_cons, PlaneForest.height_cons]
        rw [ih a (by simp), ihlist (fun s hs => ih s (by simp [hs]))]
    simp only [mirror_node, height_node, List.reverse_eq_nil_iff, List.map_eq_nil_iff,
      forestHeight_reverse, hh]

@[simp] theorem forestHeight_mirror (ts : PlaneForest) :
    PlaneForest.height (ts.map mirror) = PlaneForest.height ts := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- Reflect a vertex address by reversing each sibling index on its path.
The default subtree only totalizes this function at invalid addresses. -/
def mirrorAddress : PlaneTree → List ℕ → List ℕ
  | _, [] => []
  | t, i :: v => (t.rootDegree - 1 - i) ::
      mirrorAddress (t.children[i]?.getD leaf) v

@[simp] theorem length_mirrorAddress (t : PlaneTree) (v : List ℕ) :
    (t.mirrorAddress v).length = v.length := by
  induction v generalizing t with
  | nil => rfl
  | cons i v ih => simp [mirrorAddress, ih]

private theorem mirror_child {t s : PlaneTree} {i : ℕ}
    (h : t.children[i]? = some s) :
    t.mirror.children[t.rootDegree - 1 - i]? = some s.mirror := by
  have hi : i < t.children.length := List.getElem?_eq_some_iff.mp h |>.1
  rw [children_mirror, List.getElem?_reverse' (j := i) (by simp [rootDegree]; omega)]
  simp [List.getElem?_map, h]

/-- Fringe lookup commutes with reflection on valid addresses. -/
theorem fringe?_mirrorAddress {t s : PlaneTree} {v : List ℕ}
    (h : t.fringe? v = some s) :
    t.mirror.fringe? (t.mirrorAddress v) = some s.mirror := by
  induction v generalizing t with
  | nil =>
    have ht : t = s := Option.some.inj h
    simp [mirrorAddress, ht]
  | cons i v ih =>
    cases hc : t.children[i]? with
    | none => simp [hc] at h
    | some a =>
      have ha : a.fringe? v = some s := by simpa [hc] using h
      simp only [mirrorAddress, hc, Option.getD_some]
      change t.mirror.fringe? ((t.rootDegree - 1 - i) :: a.mirrorAddress v) = _
      rw [fringe?_cons, mirror_child hc, Option.bind_some]
      exact ih ha

theorem isVertex_mirrorAddress {t : PlaneTree} {v : List ℕ} (h : t.IsVertex v) :
    t.mirror.IsVertex (t.mirrorAddress v) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s.mirror, fringe?_mirrorAddress hs⟩

/-- Reflection is its own inverse on vertex addresses. -/
theorem mirrorAddress_mirrorAddress {t : PlaneTree} {v : List ℕ} (h : t.IsVertex v) :
    t.mirror.mirrorAddress (t.mirrorAddress v) = v := by
  induction v generalizing t with
  | nil => rfl
  | cons i v ih =>
    obtain ⟨s, hs⟩ := h
    cases hc : t.children[i]? with
    | none => simp [hc] at hs
    | some a =>
      have ha : a.IsVertex v := ⟨s, by simpa [hc] using hs⟩
      have hi : i < t.rootDegree := by
        simpa [rootDegree] using (List.getElem?_eq_some_iff.mp hc).1
      simp only [mirrorAddress, hc, Option.getD_some, mirror_child hc, rootDegree_mirror]
      rw [ih ha]
      congr 1
      omega

/-- Left and right side forests are exchanged, in reversed DFS order. -/
theorem sideForests_mirrorAddress {t : PlaneTree} {v : List ℕ} (h : t.IsVertex v) :
    t.mirror.leftSideForest (t.mirrorAddress v) = (t.rightSideForest v).reverse.map mirror ∧
    t.mirror.rightSideForest (t.mirrorAddress v) = (t.leftSideForest v).reverse.map mirror := by
  induction v generalizing t with
  | nil => simp [mirrorAddress, leftSideForest, rightSideForest]
  | cons i v ih =>
    obtain ⟨s, hs⟩ := h
    cases hc : t.children[i]? with
    | none => simp [hc] at hs
    | some a =>
      have ha : a.IsVertex v := ⟨s, by simpa [hc] using hs⟩
      have hi : i < t.children.length := (List.getElem?_eq_some_iff.mp hc).1
      have htake : t.mirror.children.take (t.rootDegree - 1 - i) =
          (t.children.drop (i + 1)).reverse.map mirror := by
        rw [children_mirror, List.take_reverse]
        simp only [List.length_map, rootDegree]
        rw [show t.children.length - (t.children.length - 1 - i) = i + 1 by omega]
        simp [List.map_drop]
      have hdrop : t.mirror.children.drop (t.rootDegree - 1 - i + 1) =
          (t.children.take i).reverse.map mirror := by
        rw [children_mirror, List.drop_reverse]
        simp only [List.length_map, rootDegree]
        rw [show t.children.length - (t.children.length - 1 - i + 1) = i by omega]
        simp [List.map_take]
      obtain ⟨hl, hr⟩ := ih ha
      simp only [mirrorAddress, hc, Option.getD_some, leftSideForest, rightSideForest,
        mirror_child hc, Option.map_some, htake, hdrop, hl, hr,
        List.reverse_append, List.map_append]
      exact ⟨trivial, trivial⟩

@[simp] theorem leftSideHeight_mirrorAddress {t : PlaneTree} {v : List ℕ}
    (h : t.IsVertex v) : t.mirror.leftSideHeight (t.mirrorAddress v) = t.rightSideHeight v := by
  simp [leftSideHeight, rightSideHeight, (sideForests_mirrorAddress h).1]

@[simp] theorem rightSideHeight_mirrorAddress {t : PlaneTree} {v : List ℕ}
    (h : t.IsVertex v) : t.mirror.rightSideHeight (t.mirrorAddress v) = t.leftSideHeight v := by
  simp [leftSideHeight, rightSideHeight, (sideForests_mirrorAddress h).2]

@[simp] theorem childMaxHeight_mirrorAddress {t : PlaneTree} {v : List ℕ}
    (h : t.IsVertex v) : t.mirror.childMaxHeight (t.mirrorAddress v) = t.childMaxHeight v := by
  obtain ⟨s, hs⟩ := h
  simp [childMaxHeight, hs, fringe?_mirrorAddress hs]

/-- Outdegree at an address (zero at an invalid address). -/
def degreeAt (t : PlaneTree) (v : List ℕ) : ℕ :=
  ((t.fringe? v).map rootDegree).getD 0

/-- The first maximal-degree vertex in the DFS (lexicographic) enumeration. -/
def hub (t : PlaneTree) : List ℕ :=
  (t.vertices.find? (fun v => t.degreeAt v == t.maxDegree)).getD []

/-- Uniqueness refers to vertex occurrences, including repeated isomorphic fringes. -/
def UniqueMaxDegree (t : PlaneTree) : Prop :=
  ∃! v, t.IsVertex v ∧ t.degreeAt v = t.maxDegree

/-- The selector always returns a genuine maximal-degree vertex. -/
theorem hub_spec (t : PlaneTree) : t.IsVertex t.hub ∧ t.degreeAt t.hub = t.maxDegree := by
  have hn : t.vertices.toFinset.Nonempty := ⟨[], by simp [mem_vertices_iff]⟩
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup t.vertices.toFinset hn (t.degreeAt)
  have heq : t.degreeAt v = t.maxDegree := he.symm
  cases hf : t.vertices.find? (fun v => t.degreeAt v == t.maxDegree) with
  | none =>
    have hn := List.find?_eq_none.mp hf v (List.mem_toFinset.mp hv)
    simp [heq] at hn
  | some u =>
    have hm := List.mem_of_find?_eq_some hf
    have hd := List.find?_some hf
    simpa [hub, hf] using And.intro ((mem_vertices_iff t u).mp hm) (by simpa using hd)

theorem UniqueMaxDegree.eq_hub {t : PlaneTree} (h : t.UniqueMaxDegree)
    {v : List ℕ} (hv : t.IsVertex v) (hd : t.degreeAt v = t.maxDegree) : v = t.hub := by
  obtain ⟨u, hu, huniq⟩ := h
  exact (huniq v ⟨hv, hd⟩).trans (huniq t.hub (hub_spec t)).symm

theorem degreeAt_mirrorAddress {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    t.mirror.degreeAt (t.mirrorAddress v) = t.degreeAt v := by
  obtain ⟨s, hs⟩ := hv
  simp only [degreeAt, hs, fringe?_mirrorAddress hs, Option.map_some, Option.getD_some,
    rootDegree_mirror]

private theorem maxDegree_mirror_le (t : PlaneTree) : t.mirror.maxDegree ≤ t.maxDegree := by
  apply Finset.sup_le
  intro v _
  cases hs : t.mirror.fringe? v with
  | none => simp
  | some s =>
    have hh := degree_le_maxDegree (fringe?_mirrorAddress hs)
    simpa only [mirror_mirror, rootDegree_mirror, hs, Option.map_some, Option.getD_some] using hh

@[simp] theorem maxDegree_mirror (t : PlaneTree) : t.mirror.maxDegree = t.maxDegree := by
  apply Nat.le_antisymm (maxDegree_mirror_le t)
  simpa only [mirror_mirror] using maxDegree_mirror_le t.mirror

/-- With a unique maximum, the selector commutes with reflection. -/
theorem hub_mirror {t : PlaneTree} (h : t.UniqueMaxDegree) :
    t.mirror.hub = t.mirrorAddress t.hub := by
  obtain ⟨hv, hd⟩ := hub_spec t.mirror
  have hm := isVertex_mirrorAddress hv
  have he := degreeAt_mirrorAddress hv
  simp only [mirror_mirror, maxDegree_mirror] at hm he hd
  have hu := h.eq_hub hm (he.trans hd)
  have hh := congrArg t.mirrorAddress hu
  have hinv := mirrorAddress_mirrorAddress hv
  simp only [mirror_mirror] at hinv
  rw [hinv] at hh
  exact hh

/-- The unique-maximum event itself is invariant under reflection. -/
theorem UniqueMaxDegree.mirror {t : PlaneTree} (h : t.UniqueMaxDegree) :
    t.mirror.UniqueMaxDegree := by
  refine ⟨t.mirrorAddress t.hub, ⟨isVertex_mirrorAddress (hub_spec t).1, ?_⟩, ?_⟩
  · rw [degreeAt_mirrorAddress (hub_spec t).1, maxDegree_mirror]
    exact (hub_spec t).2
  · rintro v ⟨hv, hd⟩
    have hm := isVertex_mirrorAddress hv
    have he := degreeAt_mirrorAddress hv
    simp only [mirror_mirror, maxDegree_mirror] at hm he hd
    have hu := h.eq_hub hm (he.trans hd)
    have hh := congrArg t.mirrorAddress hu
    have hinv := mirrorAddress_mirrorAddress hv
    simp only [mirror_mirror] at hinv
    rwa [hinv] at hh

@[simp] theorem uniqueMaxDegree_mirror_iff (t : PlaneTree) :
    t.mirror.UniqueMaxDegree ↔ t.UniqueMaxDegree := by
  constructor
  · intro h; simpa only [mirror_mirror] using h.mirror
  · exact UniqueMaxDegree.mirror

@[simp] theorem leftSideHeight_mirror_hub {t : PlaneTree} (h : t.UniqueMaxDegree) :
    t.mirror.leftSideHeight t.mirror.hub = t.rightSideHeight t.hub := by
  rw [hub_mirror h, leftSideHeight_mirrorAddress (hub_spec t).1]

@[simp] theorem rightSideHeight_mirror_hub {t : PlaneTree} (h : t.UniqueMaxDegree) :
    t.mirror.rightSideHeight t.mirror.hub = t.leftSideHeight t.hub := by
  rw [hub_mirror h, rightSideHeight_mirrorAddress (hub_spec t).1]

@[simp] theorem childMaxHeight_mirror_hub {t : PlaneTree} (h : t.UniqueMaxDegree) :
    t.mirror.childMaxHeight t.mirror.hub = t.childMaxHeight t.hub := by
  rw [hub_mirror h, childMaxHeight_mirrorAddress (hub_spec t).1]

end CriticalTrees.PlaneTree

namespace CriticalTrees.Law
@[simp] theorem treeMass_mirror (μ : PMF ℕ) (n : ℕ) (t : PlaneTree) :
    treeMass μ n t.mirror = treeMass μ n t := by simp [treeMass]
end CriticalTrees.Law
