module

public import CriticalTrees.Tree.Geometry

/-! # Forests beside a marked ancestral line

Heights count edges. The extra attachment edge in `height_le_marked` corrects
source `eq:boundH` (blueprint Lemma 15). Statements about a marked address require
that it is a vertex; the empty forest has height zero.
-/

@[expose] public section
namespace CriticalTrees
namespace PlaneForest

/-- Maximum component height, with zero for the empty forest. -/
noncomputable def height (ts : PlaneForest) : ℕ := by
  classical
  exact ts.toFinset.sup PlaneTree.height

@[simp] theorem height_nil : height [] = 0 := by classical exact (by simp [height])
@[simp] theorem height_cons (t : PlaneTree) (ts : PlaneForest) :
    height (t :: ts) = max t.height (height ts) := by classical exact (by simp [height])
@[simp] theorem height_append (ts ss : PlaneForest) :
    height (ts ++ ss) = max (height ts) (height ss) := by classical exact (by simp [height, Finset.sup_union])

theorem height_le_iff (ts : PlaneForest) (n : ℕ) :
    height ts ≤ n ↔ ∀ t ∈ ts, t.height ≤ n := by
  classical
  simp [height, Finset.sup_le_iff]

theorem le_height {ts : PlaneForest} {t : PlaneTree} (h : t ∈ ts) :
    t.height ≤ height ts := by
  classical
  exact Finset.le_sup (List.mem_toFinset.mpr h)

end PlaneForest
namespace PlaneTree

/-- Moving to a child adds exactly one to the depth of every descendant. -/
theorem height_child_add_one_le {t s : PlaneTree} {i : ℕ}
    (hi : t.children[i]? = some s) : s.height + 1 ≤ t.height := by
  have hn : s.vertices.toFinset.Nonempty := ⟨[], by simp [mem_vertices_iff]⟩
  obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_sup s.vertices.toFinset hn List.length
  have hv : i :: u ∈ t.vertices := by
    apply (mem_vertices_iff _ _).mpr
    obtain ⟨a, ha⟩ := (mem_vertices_iff _ _).mp (List.mem_toFinset.mp hu)
    exact ⟨a, by simp [hi, ha]⟩
  simpa only [List.length_cons, ← he, height] using length_le_height hv

/-- Uniform root decomposition, also valid for a leaf. -/
theorem height_le_children_height_add_one (t : PlaneTree) :
    t.height ≤ PlaneForest.height t.children + 1 := by
  apply Finset.sup_le
  intro u hu
  have hv := (mem_vertices_iff t u).mp (List.mem_toFinset.mp hu)
  cases u with
  | nil => simp
  | cons i u =>
    obtain ⟨s, hs⟩ := hv
    cases hc : t.children[i]? with
    | none => simp [hc] at hs
    | some a =>
      have ha : u ∈ a.vertices := (mem_vertices_iff _ _).mpr ⟨s, by simpa [hc] using hs⟩
      have hmem : a ∈ t.children := List.mem_of_getElem? hc
      have := (length_le_height ha).trans (PlaneForest.le_height hmem)
      simp only [List.length_cons]
      omega

theorem children_height_add_one_le {t : PlaneTree} (h : t.children ≠ []) :
    PlaneForest.height t.children + 1 ≤ t.height := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h
  have hpos : 1 ≤ t.height := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hs
    have := height_child_add_one_le (t := t) (i := i) (s := s) (by simp [hi, he])
    omega
  have hall : ∀ s ∈ t.children, s.height + 1 ≤ t.height := by
    intro s hs
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hs
    exact height_child_add_one_le (i := i) (by simp [hi, he])
  have hh : PlaneForest.height t.children ≤ t.height - 1 :=
    (PlaneForest.height_le_iff _ _).mpr (fun s hs => by have := hall s hs; omega)
  omega

/-- Side components in DFS order, on the left of strict ancestors. -/
def leftSideForest : PlaneTree → List ℕ → PlaneForest
  | _, [] => []
  | t, i :: v => t.children.take i ++
      ((t.children[i]?).map (fun s => leftSideForest s v)).getD []

/-- Side components in DFS order, on the right of strict ancestors. -/
def rightSideForest : PlaneTree → List ℕ → PlaneForest
  | _, [] => []
  | t, i :: v => ((t.children[i]?).map (fun s => rightSideForest s v)).getD [] ++
      t.children.drop (i + 1)

noncomputable def leftSideHeight (t : PlaneTree) (v : List ℕ) : ℕ := PlaneForest.height (t.leftSideForest v)
noncomputable def rightSideHeight (t : PlaneTree) (v : List ℕ) : ℕ := PlaneForest.height (t.rightSideForest v)
noncomputable def childMaxHeight (t : PlaneTree) (v : List ℕ) : ℕ :=
  ((t.fringe? v).map (fun s => PlaneForest.height s.children)).getD 0

/-- A fringe height includes all the edges leading from the original root. -/
theorem length_add_height_fringe_le {t s : PlaneTree} {v : List ℕ}
    (h : t.fringe? v = some s) : v.length + s.height ≤ t.height := by
  induction v generalizing t with
  | nil => simp only [fringe?_nil, Option.some.injEq] at h; subst s; simp
  | cons i v ih =>
    cases hc : t.children[i]? with
    | none => simp [hc] at h
    | some a =>
      have ha : a.fringe? v = some s := by simpa [hc] using h
      have := ih ha
      have := height_child_add_one_le hc
      simp only [List.length_cons]
      omega

/-- The source's lower bound, without a non-leaf assumption. -/
theorem childMaxHeight_le_height {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    t.childMaxHeight v ≤ t.height := by
  obtain ⟨s, hs⟩ := hv
  have hh : PlaneForest.height s.children ≤ s.height := by
    apply (PlaneForest.height_le_iff _ _).mpr
    intro a ha
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
    have := height_child_add_one_le (t := s) (i := i) (s := a) (by simp [hi, he])
    omega
  have := length_add_height_fringe_le hs
  simpa [childMaxHeight, hs] using hh.trans (show s.height ≤ t.height by omega)

/-- Stronger lower bound when the marked vertex has at least one child. -/
theorem childMaxHeight_add_depth_add_one_le {t s : PlaneTree} {v : List ℕ}
    (hv : t.fringe? v = some s) (hc : s.children ≠ []) :
    t.childMaxHeight v + v.length + 1 ≤ t.height := by
  have := children_height_add_one_le hc
  have := length_add_height_fringe_le hv
  simp only [childMaxHeight, hv, Option.map_some, Option.getD_some]
  omega

/-- Corrected deterministic height sandwich, including the attachment edge. -/
theorem height_le_marked {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    t.height ≤ v.length + 1 +
      max (t.childMaxHeight v) (max (t.leftSideHeight v) (t.rightSideHeight v)) := by
  induction v generalizing t with
  | nil => simpa [childMaxHeight, leftSideHeight, rightSideHeight,
      leftSideForest, rightSideForest, Nat.add_comm] using height_le_children_height_add_one t
  | cons i v ih =>
    obtain ⟨s, hs⟩ := hv
    cases hc : t.children[i]? with
    | none => simp [hc] at hs
    | some a =>
      have ha : a.IsVertex v := ⟨s, by simpa [hc] using hs⟩
      have hind := ih ha
      have hroot := height_le_children_height_add_one t
      have hchildren : PlaneForest.height t.children ≤
          max a.height (max (PlaneForest.height (t.children.take i))
            (PlaneForest.height (t.children.drop (i + 1)))) := by
        apply (PlaneForest.height_le_iff _ _).mpr
        intro b hb
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        rcases lt_trichotomy j i with hji | rfl | hij
        · have hm : t.children[j] ∈ t.children.take i := by
            exact List.mem_take_iff_getElem.mpr ⟨j, by omega, by simp⟩
          exact (PlaneForest.le_height hm).trans ((le_max_left _ _).trans (le_max_right _ _))
        · have he : t.children[j] = a := by simpa [hj] using hc
          rw [he]; exact le_max_left _ _
        · have hm : t.children[j] ∈ t.children.drop (i + 1) := by
            rw [List.mem_iff_getElem]
            exact ⟨j - (i + 1), by simp; omega, by simp; congr 1; omega⟩
          exact (PlaneForest.le_height hm).trans ((le_max_right _ _).trans (le_max_right _ _))
      simp only [childMaxHeight, fringe?_cons, hc, Option.bind_some]
      simp only [childMaxHeight] at hind
      simp only [leftSideHeight, rightSideHeight, leftSideForest, rightSideForest,
        hc, Option.map_some, Option.getD_some, PlaneForest.height_append, List.length_cons]
      simp only [leftSideHeight, rightSideHeight] at hind
      omega

/-- Exact root height, distinguishing the empty child forest. -/
theorem height_node (ts : PlaneForest) :
    (node ts).height = if ts = [] then 0 else PlaneForest.height ts + 1 := by
  split_ifs with h
  · subst ts; exact height_leaf
  · apply Nat.le_antisymm
    · simpa using height_le_children_height_add_one (node ts)
    · simpa using children_height_add_one_le (t := node ts) (by simpa using h)

end PlaneTree
end CriticalTrees
