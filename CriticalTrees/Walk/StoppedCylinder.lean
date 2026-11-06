module

public import CriticalTrees.Walk.StoppedLaw
public import CriticalTrees.LocallyFinite.BridgeLaw
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite cylinders of the actual iid walk

Every finite exploration word has its genuine iid cylinder probability. The
excursion cylinders are pairwise disjoint and identify the actual stopped word.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace CriticalTrees.Walk

/-- Exact finite-dimensional atom of the infinite iid sequence. -/
theorem prefixCounts_mass (μ : PMF ℕ) (n : ℕ) (η : Fin n → ℕ) :
    sequenceLaw μ {ω | prefixCounts n ω = η} = ∏ i, μ (η i) := by
  classical
  let extCounts : ℕ → ℕ := fun j => if h : j < n then η ⟨j, h⟩ else 0
  have hevent : {ω | prefixCounts n ω = η} =
      Set.pi (Finset.range n) (fun j => {extCounts j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
      Set.mem_singleton_iff]
    constructor
    · intro h j hj
      have hi := congrFun h ⟨j, hj⟩
      simpa [prefixCounts, extCounts, hj] using hi
    · intro h
      funext i
      simpa [prefixCounts, extCounts, i.isLt] using h i.val i.isLt
  rw [hevent]
  change (Measure.infinitePi (fun _ : ℕ => μ.toMeasure))
    (Set.pi (Finset.range n) (fun j => {extCounts j})) = _
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => μ.toMeasure)
    (s := Finset.range n) (t := fun j => {extCounts j})
    (fun j _ => measurableSet_singleton _)]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  calc
    (∏ j ∈ Finset.range n, μ (extCounts j)) =
        ∏ i : Fin n, μ (extCounts i.val) :=
      (Fin.prod_univ_eq_prod_range (fun j => μ (extCounts j)) n).symm
    _ = ∏ i : Fin n, μ (η i) := by simp [extCounts]

/-- Every short prefix is the corresponding prefix of a longer observation. -/
theorem prefixSteps_take (ω : SampleSpace) {m n : ℕ} (hmn : m ≤ n) :
    (prefixSteps n ω).take m = prefixSteps m ω := by
  apply List.ext_getElem
  · simp [length_prefixSteps, min_eq_left hmn]
  · intro i hi hj
    simp [prefixSteps, stepWord, prefixCounts]

/-- The count prefix is exactly recovered from a valid integer increment word. -/
theorem prefixSteps_eq_iff_counts {n : ℕ} {x : List ℤ} (hlen : x.length = n)
    (hge : ∀ a ∈ x, -1 ≤ a) (ω : SampleSpace) :
    prefixSteps n ω = x ↔ prefixCounts n ω = countsOfWord n x := by
  constructor
  · intro h
    have h' := congrArg (countsOfWord n) h
    simpa only [prefixSteps, countsOfWord_stepWord] using h'
  · intro h
    change stepWord (prefixCounts n ω) = x
    rw [h]
    exact stepWord_countsOfWord hlen hge

/-- Exact iid atom of any valid finite increment word. -/
theorem prefixSteps_mass (μ : PMF ℕ) {n : ℕ} {x : List ℤ} (hlen : x.length = n)
    (hge : ∀ a ∈ x, -1 ≤ a) :
    sequenceLaw μ {ω | prefixSteps n ω = x} = walkWeight μ x := by
  have hevent : {ω | prefixSteps n ω = x} =
      {ω | prefixCounts n ω = countsOfWord n x} :=
    Set.ext (fun ω => prefixSteps_eq_iff_counts hlen hge ω)
  rw [hevent, prefixCounts_mass, ← walkWeight_stepWord μ,
    stepWord_countsOfWord hlen hge]

/-- A sequence cannot have two distinct excursion-ending prefix times. -/
theorem hitEvent_unique {ω : SampleSpace} {m n : ℕ}
    (hm : ω ∈ hitEvent m) (hn : ω ∈ hitEvent n) : m = n := by
  change IsTreeExcursion (prefixSteps m ω) at hm
  change IsTreeExcursion (prefixSteps n ω) at hn
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have hpos := hn.2.2 m (by simpa using hlt)
    rw [prefixSteps_take ω hlt.le] at hpos
    have hneg := hm.2.1
    omega
  · exact heq
  · have hpos := hm.2.2 n (by simpa using hgt)
    rw [prefixSteps_take ω hgt.le] at hpos
    have hneg := hn.2.1
    omega

/-- Any excursion prefix is the actual least excursion prefix. -/
theorem firstPassageWord_eq_of_hit {ω : SampleSpace} {n : ℕ}
    (hn : ω ∈ hitEvent n) : firstPassageWord ω = prefixSteps n ω := by
  classical
  have hex : ∃ m, ω ∈ hitEvent m := ⟨n, hn⟩
  have hfind : Nat.find hex = n := hitEvent_unique (Nat.find_spec hex) hn
  simp only [firstPassageWord, dite_eq_left hex, hfind]

/-- A valid finite excursion is the stopped word exactly when it is the observed prefix. -/
theorem firstPassageWord_eq_iff_prefix {x : List ℤ} (hx : IsTreeExcursion x)
    (ω : SampleSpace) :
    firstPassageWord ω = x ↔ prefixSteps x.length ω = x := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ n, ω ∈ hitEvent n
    · simp only [firstPassageWord, dite_eq_left hex] at h
      have hlen := congrArg List.length h
      rw [length_prefixSteps] at hlen
      rwa [hlen] at h
    · simp only [firstPassageWord, dite_eq_right hex] at h
      have hsum := congrArg List.sum h
      have hxsum := hx.2.1
      simp only [List.sum_nil] at hsum
      omega
  · intro h
    have hhit : ω ∈ hitEvent x.length := by
      change IsTreeExcursion (prefixSteps x.length ω)
      rwa [h]
    exact (firstPassageWord_eq_of_hit hhit).trans h

/-- The actual iid cylinder realizing the DFS code of the tree. -/
def treeCylinder (t : PlaneTree) : Set SampleSpace :=
  {ω | prefixSteps t.size ω = t.increments}

theorem measurableSet_treeCylinder (t : PlaneTree) : MeasurableSet (treeCylinder t) := by
  have hevent : treeCylinder t =
      {ω | prefixCounts t.size ω = countsOfWord t.size t.increments} :=
    Set.ext (fun ω => prefixSteps_eq_iff_counts (PlaneTree.length_increments t)
      (fun a ha => PlaneTree.neg_one_le_increment t ha) ω)
  rw [hevent]
  exact measurable_prefixCounts t.size (measurableSet_singleton _)

/-- Tree-cylinder probability is the genuine offspring-product weight. -/
theorem treeCylinder_mass (μ : PMF ℕ) (t : PlaneTree) :
    sequenceLaw μ (treeCylinder t) = t.weight μ := by
  rw [treeCylinder, prefixSteps_mass μ (PlaneTree.length_increments t)
    (fun a ha => PlaneTree.neg_one_le_increment t ha), PlaneTree.walkWeight_increments]

theorem mem_hitEvent_of_mem_treeCylinder {ω : SampleSpace} {t : PlaneTree}
    (h : ω ∈ treeCylinder t) : ω ∈ hitEvent t.size := by
  change IsTreeExcursion (prefixSteps t.size ω)
  rw [show prefixSteps t.size ω = t.increments from h]
  exact PlaneTree.isTreeExcursion_increments t

/-- Distinct tree codes specify disjoint first-passage cylinders, regardless of their sizes. -/
theorem pairwise_disjoint_treeCylinder : Pairwise (Function.onFun Disjoint treeCylinder) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro ω hs ht
  have hsize := hitEvent_unique (mem_hitEvent_of_mem_treeCylinder hs)
    (mem_hitEvent_of_mem_treeCylinder ht)
  have hcode : s.increments = t.increments := by
    calc
      s.increments = prefixSteps s.size ω := hs.symm
      _ = prefixSteps t.size ω := by rw [hsize]
      _ = t.increments := ht
  exact hst (PlaneTree.increments_injective hcode)

/-- Tree cylinders are exactly the singleton fibers of the actual stopped word. -/
theorem firstPassageWord_eq_increments (t : PlaneTree) :
    {ω | firstPassageWord ω = t.increments} = treeCylinder t := by
  ext ω
  change (firstPassageWord ω = t.increments) ↔ prefixSteps t.size ω = t.increments
  rw [firstPassageWord_eq_iff_prefix (PlaneTree.isTreeExcursion_increments t),
    PlaneTree.length_increments]

end CriticalTrees.Walk
