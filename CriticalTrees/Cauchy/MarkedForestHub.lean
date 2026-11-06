module

public import CriticalTrees.Cauchy.MarkedForest
public import CriticalTrees.Tree.DegreeBound

/-! # A uniquely largest step identifies the hub

This is the degree/uniqueness part of blueprint Lemma 10. The assumption is a
permutation identity for the *entire* decoded word, and does not assume any
marked-vertex geometry. The appended step is `D - 1`, so the degree is `D`.
-/

@[expose] public section
namespace CriticalTrees.PlaneTree

private theorem map_degreeAt_vertices (t : PlaneTree) :
    t.vertices.map t.degreeAt = t.degrees := by
  have h := congrArg (List.map (fun x : Option ℕ => x.getD 0))
    (map_fringe?_vertices_rootDegree t)
  change t.vertices.map (fun u => ((t.fringe? u).map rootDegree).getD 0) = _
  simpa only [List.map_map, Function.comp_def, Option.getD_some, List.map_id'] using h

private theorem map_incrementAt_vertices (t : PlaneTree) :
    t.vertices.map (fun v => (t.degreeAt v : ℤ) - 1) = t.increments := by
  rw [increments, ← map_degreeAt_vertices, List.map_map]
  rfl

/-- A strictly largest increment occurring once gives a unique maximal-degree vertex. -/
theorem hub_of_increment_perm {t : PlaneTree} {xs : List ℤ} {D : ℕ}
    (hperm : t.increments.Perm (xs ++ [(D : ℤ) - 1]))
    (hsmall : ∀ x ∈ xs, x < (D : ℤ) - 1) :
    t.degreeAt t.hub = D ∧ t.maxDegree = D ∧ t.UniqueMaxDegree := by
  classical
  have hc0 : xs.countP (fun x => x == (D : ℤ) - 1) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    have := hsmall x hx
    simpa only [beq_iff_eq] using (ne_of_lt this)
  have hc : t.vertices.countP (fun v => (t.degreeAt v : ℤ) - 1 == (D : ℤ) - 1) = 1 := by
    have hh := hperm.countP_eq (fun x => x == (D : ℤ) - 1)
    rw [← map_incrementAt_vertices, List.countP_map] at hh
    simpa [hc0, Function.comp_def] using hh
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp (hc ▸ List.countP_eq_length_filter.symm)
  have hu_mem : u ∈ t.vertices ∧ (t.degreeAt u : ℤ) - 1 = (D : ℤ) - 1 := by
    have : u ∈ t.vertices.filter (fun v => (t.degreeAt v : ℤ) - 1 == (D : ℤ) - 1) := by
      rw [hu]; simp
    simpa using this
  have hud : t.degreeAt u = D := by omega
  have hmax : t.maxDegree = D := by
    apply Nat.le_antisymm
    · apply (maxDegree_le_iff_forall_mem_degrees t D).mpr
      intro d hd
      have hm : (d : ℤ) - 1 ∈ t.increments := List.mem_map.mpr ⟨d, hd, rfl⟩
      have hm := hperm.mem_iff.mp hm
      rcases List.mem_append.mp hm with hm | hm
      · have := hsmall _ hm; omega
      · simp only [List.mem_singleton] at hm; omega
    · obtain ⟨s, hs⟩ := (mem_vertices_iff _ _).mp hu_mem.1
      have hh := degree_le_maxDegree hs
      simpa only [← hud, degreeAt, hs, Option.map_some, Option.getD_some] using hh
  have huniq : t.UniqueMaxDegree := by
    refine ⟨u, ⟨(mem_vertices_iff _ _).mp hu_mem.1, hud.trans hmax.symm⟩, ?_⟩
    rintro v ⟨hv, hd⟩
    have hm : v ∈ t.vertices.filter (fun v => (t.degreeAt v : ℤ) - 1 == (D : ℤ) - 1) := by
      simp only [List.mem_filter, beq_iff_eq, hd, hmax, and_true]
      exact (mem_vertices_iff _ _).mpr hv
    rw [hu] at hm
    exact List.mem_singleton.mp hm
  exact ⟨(hub_spec t).2.trans hmax, hmax, huniq⟩

end CriticalTrees.PlaneTree

namespace CriticalTrees

/-- Cycle-lemma invariance: rotating a bridge does not change its Vervaat tree word. -/
theorem vervaatWord_eq_of_rotate {n : ℕ} (x y : bridgeWords n) {j : ℕ}
    (hy : y.val = x.val.rotate j) : vervaatWord y = vervaatWord x := by
  let k := (j + (vervaatIndex y).val) % n
  have hn : 0 < n := Nat.zero_lt_of_lt (vervaatIndex x).isLt
  have hrot : x.val.rotate k = vervaatWord y := by
    dsimp [k]
    have heq : (j + (vervaatIndex y).val) % n =
        (j + (vervaatIndex y).val) % x.val.length := by rw [x.property.1]
    rw [heq, List.rotate_mod]
    simp only [vervaatWord, hy, List.rotate_rotate]
  have he : IsTreeExcursion (x.val.rotate k) := hrot ▸ isTreeExcursion_vervaatWord y
  have hk : k = (vervaatIndex x).val :=
    (exists_unique_rotate_isTreeExcursion x.property).unique
      ⟨Nat.mod_lt _ hn, he⟩ ⟨(vervaatIndex x).isLt, isTreeExcursion_vervaatWord x⟩
  rw [hk] at hrot
  exact hrot.symm

namespace Cauchy

/-- Append the artificial increment, retaining all bridge side conditions. -/
def markedBridge (xs : List ℤ) (hge : ∀ x ∈ xs, -1 ≤ x) (hs : xs.sum ≤ 0) :
    bridgeWords (xs.length + 1) :=
  ⟨xs ++ [-1 - xs.sum], by
    refine ⟨by simp, ?_, by simp⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hge x hx
    · simp only [List.mem_singleton] at hx
      omega⟩

/-- The marked bridge always decodes after Vervaat rotation. -/
theorem exists_markedTree (xs : List ℤ) (hge : ∀ x ∈ xs, -1 ≤ x) (hs : xs.sum ≤ 0) :
    ∃ t, PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge hs)) = some t :=
  PlaneTree.exists_ofIncrements?_eq_some _ (isTreeExcursion_vervaatWord _)

/-- On the deterministic good event, the appended jump is the unique hub.
No assertion about the hub's attachment forests or depth is included here. -/
theorem markedTree_hub {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) (hsmall : ∀ x ∈ xs, x + 1 < -xs.sum)
    {t : PlaneTree}
    (ht : PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge (by omega))) = some t) :
    t.degreeAt t.hub = (-xs.sum).toNat ∧ t.maxDegree = (-xs.sum).toNat ∧
      t.UniqueMaxDegree := by
  have hnat : ((-xs.sum).toNat : ℤ) = -xs.sum := Int.toNat_of_nonneg (by omega)
  apply PlaneTree.hub_of_increment_perm (xs := xs)
  · rw [PlaneTree.increments_ofIncrements? ht]
    change ((xs ++ [-1 - xs.sum]).rotate _).Perm _
    rw [hnat, show -xs.sum - 1 = -1 - xs.sum by omega]
    exact List.rotate_perm _ _
  · intro x hx
    have := hsmall x hx
    rw [hnat]
    omega

end Cauchy
end CriticalTrees
