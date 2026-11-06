module

public import CriticalTrees.Optimality.StochasticOrderReconstruction

/-! # Exact heights of connected reconstructions -/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

/-- Vertices of the component anchored at `r` in the cut forest. -/
noncomputable def cutComponent (T : LabeledTree n) (i j r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => cutAnchor T i j v = r)

/-- Height internal to a component, independent of its eventual attachment. -/
noncomputable def cutComponentHeight (T : LabeledTree n) (i j r : Fin n) : ℕ :=
  (cutComponent T i j r).sup (cutDepth T i j)

theorem cutDepth_le_componentHeight (T : LabeledTree n) (i j v : Fin n) :
    cutDepth T i j v ≤ cutComponentHeight T i j (cutAnchor T i j v) := by
  apply Finset.le_sup
  simp [cutComponent]

theorem depth_add_componentHeight_le (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    (r : Fin n) :
    U.depth r + cutComponentHeight T i j r ≤ U.height := by
  have hcomp : cutComponentHeight T i j r ≤ U.height - U.depth r := by
    apply Finset.sup_le
    intro v hv
    have ha : cutAnchor T i j v = r := (Finset.mem_filter.mp hv).2
    have hd := depth_eq_cutAnchor_add T U i j S hr hp v
    rw [ha] at hd
    have := U.depth_le_height v
    omega
  have := U.depth_le_height r
  omega

/-- Height is the maximum of the root component and the translated heights
of all other components. This includes components of height zero. -/
theorem height_eq_cutComponents (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S) :
    U.height = max (cutComponentHeight T i j T.root)
      ((cutSet T i j).sup (fun r => U.depth r + cutComponentHeight T i j r)) := by
  apply Nat.le_antisymm
  · change Finset.univ.sup U.depth ≤ _
    apply Finset.sup_le
    intro v _
    have hd := depth_eq_cutAnchor_add T U i j S hr hp v
    have hcomp := cutDepth_le_componentHeight T i j v
    rcases cutAnchor_boundary T i j v with ha | ha
    · rw [ha, ← hr, U.depth_root] at hd
      rw [ha] at hcomp
      exact (by omega : U.depth v ≤ cutComponentHeight T i j T.root).trans (le_max_left _ _)
    · have hh := Finset.le_sup (f := fun r => U.depth r + cutComponentHeight T i j r) ha
      exact (by omega : U.depth v ≤
        (cutSet T i j).sup (fun r => U.depth r + cutComponentHeight T i j r)).trans
          (le_max_right _ _)
  · apply max_le
    · have h := depth_add_componentHeight_le T U i j S hr hp T.root
      simpa only [← hr, U.depth_root, Nat.zero_add] using h
    · apply Finset.sup_le
      intro r _
      exact depth_add_componentHeight_le T U i j S hr hp r

theorem depth_cutRoot_eq (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    {r : Fin n} (hrcut : r ∈ cutSet T i j) :
    U.depth r = U.depth (if r ∈ S then i else j) + 1 := by
  have hne : r ≠ U.root := by
    rw [hr]
    exact ((mem_cutSet T i j r).mp hrcut).1
  rw [U.depth_eq_parent_add_one r hne, hp, rebuiltParent_of_cut T i j S hrcut]

/-- The two-basket height formula, before substituting the depths of the
attachment vertices in cases A and B. -/
theorem height_eq_two_baskets (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    (hS : S ⊆ cutSet T i j) :
    U.height = max (cutComponentHeight T i j T.root)
      (max (U.depth i + S.sup (fun r => 1 + cutComponentHeight T i j r))
        (U.depth j + ((cutSet T i j) \ S).sup (fun r => 1 + cutComponentHeight T i j r))) := by
  have hbound (r : Fin n) (hrcut : r ∈ cutSet T i j) :
      U.depth (if r ∈ S then i else j) + (1 + cutComponentHeight T i j r) ≤ U.height := by
    have h := depth_add_componentHeight_le T U i j S hr hp r
    rw [depth_cutRoot_eq T U i j S hr hp hrcut] at h
    omega
  apply Nat.le_antisymm
  · rw [height_eq_cutComponents T U i j S hr hp]
    apply max_le (le_max_left _ _)
    apply Finset.sup_le
    intro r hrcut
    rw [depth_cutRoot_eq T U i j S hr hp hrcut]
    by_cases hs : r ∈ S
    · rw [ite_eq_left hs]
      have hsup := Finset.le_sup (f := fun r => 1 + cutComponentHeight T i j r) hs
      have hh : U.depth i + 1 + cutComponentHeight T i j r ≤
          U.depth i + S.sup (fun r => 1 + cutComponentHeight T i j r) := by omega
      exact hh.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [ite_eq_right hs]
      have hm : r ∈ cutSet T i j \ S := Finset.mem_sdiff.mpr ⟨hrcut, hs⟩
      have hsup := Finset.le_sup (f := fun r => 1 + cutComponentHeight T i j r) hm
      have hh : U.depth j + 1 + cutComponentHeight T i j r ≤
          U.depth j + (cutSet T i j \ S).sup (fun r => 1 + cutComponentHeight T i j r) := by omega
      exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))
  · apply max_le
    · exact (le_max_left _ _).trans (le_of_eq (height_eq_cutComponents T U i j S hr hp).symm)
    · apply max_le
      · have hsbound : S.sup (fun r => 1 + cutComponentHeight T i j r) ≤ U.height - U.depth i := by
          apply Finset.sup_le
          intro r hrS
          have hh := hbound r (hS hrS)
          rw [ite_eq_left hrS] at hh
          omega
        have := U.depth_le_height i
        omega
      · have hsbound : (cutSet T i j \ S).sup (fun r => 1 + cutComponentHeight T i j r) ≤
            U.height - U.depth j := by
          apply Finset.sup_le
          intro r hrS
          have hm := Finset.mem_sdiff.mp hrS
          have hh := hbound r hm.1
          rw [ite_eq_right hm.2] at hh
          omega
        have := U.depth_le_height j
        omega

theorem depth_root_component (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    {v : Fin n} (hv : cutAnchor T i j v = T.root) : U.depth v = cutDepth T i j v := by
  have hd := depth_eq_cutAnchor_add T U i j S hr hp v
  simpa only [hv, ← hr, U.depth_root, Nat.zero_add] using hd

/-- Prop 28, case A: both attachment depths are fixed by the root component. -/
theorem height_caseA (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    (hS : S ⊆ cutSet T i j) (hi : cutAnchor T i j i = T.root)
    (hj : cutAnchor T i j j = T.root) :
    U.height = max (cutComponentHeight T i j T.root)
      (max (cutDepth T i j i + S.sup (fun r => 1 + cutComponentHeight T i j r))
        (cutDepth T i j j + ((cutSet T i j) \ S).sup
          (fun r => 1 + cutComponentHeight T i j r))) := by
  rw [height_eq_two_baskets T U i j S hr hp hS,
    depth_root_component T U i j S hr hp hi, depth_root_component T U i j S hr hp hj]

/-- Prop 28, case B: remove the forced connecting component and absorb its
height into the baseline. `B` comprises children of the lower attachment hub. -/
theorem height_caseB (T U : LabeledTree n) (i j : Fin n)
    (B : Finset (Fin n)) (hr : U.root = T.root)
    (hp : U.parent = rebuiltParent T i j (cutSet T i j \ B))
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j ≠ T.root)
    (hB : B ⊆ (cutSet T i j).erase (cutAnchor T i j j)) :
    U.height =
      max (max (cutComponentHeight T i j T.root)
        (cutDepth T i j i + 1 + cutComponentHeight T i j (cutAnchor T i j j)))
      (max (cutDepth T i j i +
        ((cutSet T i j).erase (cutAnchor T i j j) \ B).sup
          (fun r => 1 + cutComponentHeight T i j r))
        (cutDepth T i j i + 1 + cutDepth T i j j +
          B.sup (fun r => 1 + cutComponentHeight T i j r))) := by
  have hρ := (cutAnchor_boundary T i j j).resolve_left hj
  have hBsub : B ⊆ cutSet T i j := fun r hrB => Finset.mem_of_mem_erase (hB hrB)
  have hρnot : cutAnchor T i j j ∉ B := by
    intro h
    exact (Finset.mem_erase.mp (hB h)).1 rfl
  have hdi := depth_root_component T U i j (cutSet T i j \ B) hr hp hi
  have hdρ := depth_cutRoot_eq T U i j (cutSet T i j \ B) hr hp hρ
  rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨hρ, hρnot⟩), hdi] at hdρ
  have hdj := depth_eq_cutAnchor_add T U i j (cutSet T i j \ B) hr hp j
  rw [hdρ] at hdj
  have hsplit : cutSet T i j \ B =
      insert (cutAnchor T i j j) ((cutSet T i j).erase (cutAnchor T i j j) \ B) := by
    ext r
    by_cases heq : r = cutAnchor T i j j
    · subst r
      simp [hρ, hρnot]
    · simp [Finset.mem_sdiff, Finset.mem_erase, heq]
  rw [height_eq_two_baskets T U i j (cutSet T i j \ B) hr hp Finset.sdiff_subset,
    hdi, hdj, Finset.sdiff_sdiff_eq_self hBsub, hsplit, Finset.sup_insert]
  omega

end CriticalTrees.Optimality
