module

public import CriticalTrees.Walk.StoppedDistribution

/-!
# Identification with the first hitting time of -1

For the integer skip-free walk the excursion-ending time is exactly the first
time at which the partial sum is -1. It is strictly positive, as in the paper.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace CriticalTrees.Walk

/-- The walk starts at zero and sums the shifted offspring increments. -/
def partialSum (n : ℕ) (ω : SampleSpace) : ℤ := (prefixSteps n ω).sum

@[simp] theorem partialSum_zero (ω : SampleSpace) : partialSum 0 ω = 0 := by
  simp [partialSum]

/-- Each step is an offspring count minus one, so the walk is skip-free downwards. -/
theorem partialSum_succ (n : ℕ) (ω : SampleSpace) :
    partialSum (n + 1) ω = partialSum n ω + (ω n : ℤ) - 1 := by
  have hword : prefixSteps (n + 1) ω =
      (prefixSteps n ω).concat ((ω n : ℤ) - 1) :=
    List.ofFn_succ' (fun i : Fin (n + 1) => (ω i.val : ℤ) - 1)
  simp only [partialSum, hword, List.sum_concat]
  omega

/-- A prefix is a tree excursion exactly when its endpoint is the first hit of -1. -/
theorem hitEvent_iff_firstMinusOne (ω : SampleSpace) (n : ℕ) :
    ω ∈ hitEvent n ↔ partialSum n ω = -1 ∧ ∀ m < n, partialSum m ω ≠ -1 := by
  constructor
  · intro h
    change IsTreeExcursion (prefixSteps n ω) at h
    refine ⟨h.2.1, fun m hmn hm => ?_⟩
    have hp := h.2.2 m (by simpa using hmn)
    rw [prefixSteps_take ω hmn.le] at hp
    change 0 ≤ partialSum m ω at hp
    omega
  · rintro ⟨hend, hno⟩
    have hnonneg : ∀ m, m < n → 0 ≤ partialSum m ω := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmn
        have hprev := ih (by omega)
        have hstep := partialSum_succ m ω
        have hne := hno (m + 1) hmn
        have hcount : (0 : ℤ) ≤ (ω m : ℤ) := by omega
        omega
    change IsTreeExcursion (prefixSteps n ω)
    refine ⟨?_, hend, fun m hm => ?_⟩
    · intro a ha
      simp only [prefixSteps, stepWord] at ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      omega
    · have hmn : m < n := by simpa using hm
      rw [prefixSteps_take ω hmn.le]
      exact hnonneg m hmn

/-- Existence of an excursion prefix is precisely eventual hitting of -1. -/
theorem exists_hitEvent_iff (ω : SampleSpace) :
    (∃ n, ω ∈ hitEvent n) ↔ ∃ n, partialSum n ω = -1 := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, ((hitEvent_iff_firstMinusOne ω n).mp hn).1⟩
  · intro h
    refine ⟨Nat.find h, (hitEvent_iff_firstMinusOne ω (Nat.find h)).mpr ?_⟩
    exact ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

/-- The stopped word is exactly the increment word up to the first hit of -1. -/
theorem firstPassageWord_eq_firstMinusOne {ω : SampleSpace}
    (h : ∃ n, partialSum n ω = -1) :
    firstPassageWord ω = prefixSteps (Nat.find h) ω := by
  apply firstPassageWord_eq_of_hit
  apply (hitEvent_iff_firstMinusOne ω (Nat.find h)).mpr
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

/-- The first hit cannot occur at time zero. -/
theorem firstMinusOne_pos {ω : SampleSpace} (h : ∃ n, partialSum n ω = -1) :
    0 < Nat.find h := by
  have hh := Nat.find_spec h
  by_contra hpos
  have hz : Nat.find h = 0 := by omega
  simp [hz] at hh

/-- In particular the actual iid walk almost surely has the paper's positive hitting time. -/
theorem ae_hits_minusOne (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (hne : μ 1 ≠ 1) :
    ∀ᵐ ω ∂sequenceLaw μ, ∃ n, 0 < n ∧ partialSum n ω = -1 := by
  filter_upwards [ae_hits μ hm hne] with ω hω
  have h := (exists_hitEvent_iff ω).mp hω
  exact ⟨Nat.find h, firstMinusOne_pos h, Nat.find_spec h⟩

/-- The source's positive leaf atom excludes the deterministic unary law. -/
theorem nonunary_of_zero_atom {μ : PMF ℕ} (h0 : μ 0 ≠ 0) : μ 1 ≠ 1 := by
  intro hunary
  have hsupport := (μ.apply_eq_one_iff 1).mp hunary
  have hmem : 0 ∈ μ.support := h0
  rw [hsupport] at hmem
  simp at hmem

/-- DFS stopped-walk law with the paper's positive-leaf-atom hypothesis. -/
theorem stopped_dfs_law_of_zero_atom (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (h0 : μ 0 ≠ 0)
    (A : Set (List ℤ)) :
    sequenceLaw μ {ω | firstPassageWord ω ∈ A} =
      LocallyFinite.bienaymeLaw μ.toMeasure
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | t.increments ∈ A}) :=
  stopped_dfs_law μ hm (nonunary_of_zero_atom h0) A

/-- BFS stopped-walk law with the paper's positive-leaf-atom hypothesis. -/
theorem stopped_bfs_law_of_zero_atom (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (h0 : μ 0 ≠ 0)
    (A : Set (List ℤ)) :
    sequenceLaw μ {ω | firstPassageWord ω ∈ A} =
      LocallyFinite.bienaymeLaw μ.toMeasure
        (PlaneTree.toLocallyFinite ''
          {t : PlaneTree | PlaneForest.breadthFirstIncrements [t] ∈ A}) :=
  stopped_bfs_law μ hm (nonunary_of_zero_atom h0) A

end CriticalTrees.Walk
