module

public import CriticalTrees.Cauchy.LocalBridgeCounting
import Mathlib.Tactic

/-! # Union and disjoint-union bounds for marked bridge increments

For the lower bound we retain samples whose other increments are all below the
cutoff. These marked events are disjoint, making a factorial-moment correction
unnecessary. This is the uniqueness form of the blueprint's counting argument.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- The retained sample has no increment above `y`. -/
def retainedBelow (m : ℕ) (y : ℝ) : Set (Fin m → ℕ) :=
  {ω | ∀ j, (ω j : ℝ) - 1 ≤ y}

/-- A fixed marked large increment and an event of the other coordinates. -/
def markedBridgeEvent (m : ℕ) (y : ℝ) (A : Set (Fin m → ℕ)) (i : Fin (m + 1)) :
    Set (Fin (m + 1) → ℕ) :=
  {ω | ω ∈ countBridges (m + 1) ∧ y < (ω i : ℝ) - 1 ∧
    (fun j : Fin m => ω (i.succAbove j)) ∈ A}

/-- The first-moment union bound for large bridge increments. -/
theorem large_bridge_probability_le_marked (μ : PMF ℕ) (m : ℕ) (y : ℝ) :
    ((Measure.pi fun _ : Fin (m + 1) => μ.toMeasure) (largeBridgeEvent (m + 1) y)).toReal ≤
      ((m + 1 : ℕ) : ℝ) *
        ∫ ω : Fin m → ℕ, bridgeCompletionWeight μ m y ω
          ∂(Measure.pi fun _ : Fin m => μ.toMeasure) := by
  have heq : largeBridgeEvent (m + 1) y =
      ⋃ i : Fin (m + 1), markedBridgeEvent m y univ i := by
    ext ω
    simp only [largeBridgeEvent, markedBridgeEvent, mem_inter_iff, mem_ofPred_eq,
      mem_iUnion, mem_univ, and_true]
    exact ⟨fun h => by obtain ⟨i, hi⟩ := h.2; exact ⟨i, h.1, hi⟩,
      fun ⟨i, h, hi⟩ => ⟨h, i, hi⟩⟩
  rw [heq]
  apply (measureReal_iUnion_fintype_le _).trans_eq
  have hi (i : Fin (m + 1)) :
      ((Measure.pi fun _ : Fin (m + 1) => μ.toMeasure) (markedBridgeEvent m y univ i)).toReal =
        ∫ ω : Fin m → ℕ, bridgeCompletionWeight μ m y ω
          ∂(Measure.pi fun _ : Fin m => μ.toMeasure) := by
    simpa only [Set.indicator_univ, markedBridgeEvent] using marked_bridge_measure μ m y univ i
  change (∑ i : Fin (m + 1),
    ((Measure.pi fun _ : Fin (m + 1) => μ.toMeasure) (markedBridgeEvent m y univ i)).toReal) = _
  simp_rw [hi]
  simp

/-- Disjoint marks give a matching lower bound when all other increments are
below the cutoff. -/
theorem unique_large_marked_le_probability (μ : PMF ℕ) (m : ℕ) (y : ℝ) :
    ((m + 1 : ℕ) : ℝ) *
        (∫ ω : Fin m → ℕ, (retainedBelow m y).indicator (bridgeCompletionWeight μ m y) ω
          ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) ≤
      ((Measure.pi fun _ : Fin (m + 1) => μ.toMeasure) (largeBridgeEvent (m + 1) y)).toReal := by
  let E := markedBridgeEvent m y (retainedBelow m y)
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hωi hωj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    have hsmall := hωi.2.2 k
    change (ω (i.succAbove k) : ℝ) - 1 ≤ y at hsmall
    rw [hk] at hsmall
    have hlarge := hωj.2.1
    linarith
  have hsub : (⋃ i : Fin (m + 1), E i) ⊆ largeBridgeEvent (m + 1) y := by
    intro ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.mp hω
    exact ⟨hi.1, i, hi.2.1⟩
  have hmeasure := measure_iUnion (μ := Measure.pi fun _ : Fin (m + 1) => μ.toMeasure)
    hd (fun i => (Set.to_countable (E i)).measurableSet)
  have heq : ((Measure.pi fun _ : Fin (m + 1) => μ.toMeasure) (⋃ i, E i)).toReal =
      ((m + 1 : ℕ) : ℝ) *
        ∫ ω : Fin m → ℕ, (retainedBelow m y).indicator (bridgeCompletionWeight μ m y) ω
          ∂(Measure.pi fun _ : Fin m => μ.toMeasure) := by
    rw [hmeasure, tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    simp_rw [show ∀ i, ((Measure.pi fun _ : Fin (m + 1) => μ.toMeasure) (E i)).toReal =
      ∫ ω : Fin m → ℕ, (retainedBelow m y).indicator (bridgeCompletionWeight μ m y) ω
        ∂(Measure.pi fun _ : Fin m => μ.toMeasure) from fun i => marked_bridge_measure μ m y _ i]
    simp
  rw [← heq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

end CriticalTrees.Cauchy
