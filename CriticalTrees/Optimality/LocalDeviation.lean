module

public import CriticalTrees.Optimality.LocalDeviationSmallGap
public import CriticalTrees.Optimality.LocalDeviationLargeGap

/-! # Full uniform local-deviation ratio, including bounded integer gaps

This proves source `lem:localLDP` by the repaired two-regime argument. The
denominator is proved positive, so no totalized zero-division convention is used.
-/

@[expose] public section

open MeasureTheory Filter CriticalTrees.Probability
open scoped BigOperators NNReal Topology

namespace CriticalTrees.Optimality

theorem local_deviation_ratio_with_positive_denominator (K : ℕ)
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0)
    (h1 : ∃ j, j.val = 1 ∧ 0 < ν j) (hhigher : ∃ j, 2 ≤ j.val ∧ 0 < ν j)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε)
    (hmean : (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ N : ℕ, ∀ m : ℕ, N < m →
      ∀ c : ℝ≥0, (c : ℝ) ≤ ε → ∀ s r : ℝ, 0 ≤ s → s < δ →
      max s (δ / 2) < r → r ≤ δ → ∀ k l : ℤ,
      (k : ℝ) = -(δ - r) * m → (l : ℝ) = -(δ - s) * m →
      0 < integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ∧
      integerSumMass (unaryPerturbationLaw ν h0 c) m k /
        integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ≤ q ^ ((r - s) * m) := by
  let a : ℝ := δ / (4 * ((K : ℝ) + 1) ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨D, hD, hlarge⟩ := eventually_local_deviation_large_gap
    ν h0 h1 hhigher ε δ hε hδ hmass hmean
  have hsmall := eventually_local_deviation_small_gap ν h0 h1 hhigher ε δ hε hδ hmass hmean D hD
  have hall : ∀ᶠ m : ℕ in atTop,
      ∀ c : ℝ≥0, (c : ℝ) ≤ ε → ∀ s r : ℝ, 0 ≤ s → s < δ →
      max s (δ / 2) < r → r ≤ δ → ∀ k l : ℤ,
      (k : ℝ) = -(δ - r) * m → (l : ℝ) = -(δ - s) * m →
      0 < integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ∧
      integerSumMass (unaryPerturbationLaw ν h0 c) m k /
        integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ≤
          (Real.exp (-a / 4)) ^ ((r - s) * m) := by
    filter_upwards [hlarge, hsmall] with m hl hs
    intro c hc s r hs0 hsδ hr hrδ k l hk hl'
    rcases le_total ((r - s) * (m : ℝ)) D with hd | hd
    · exact hs c hc s r hs0 hsδ hr hrδ k l hk hl' hd
    · exact hl c hc s r hs0 hsδ hr hrδ k l hk hl' hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  have hq := exponential_gap_base_mem_Ioo ha
  exact ⟨Real.exp (-a / 4), hq.1, hq.2, N, fun m hm => hN m (Nat.le_of_lt hm)⟩

/-- The exact source-shaped ratio statement, with its original uniform order. -/
theorem local_deviation_ratio (K : ℕ) (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0)
    (h1 : ∃ j, j.val = 1 ∧ 0 < ν j) (hhigher : ∃ j, 2 ≤ j.val ∧ 0 < ν j)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε)
    (hmean : (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ N : ℕ, ∀ m : ℕ, N < m →
      ∀ c : ℝ≥0, (c : ℝ) ≤ ε → ∀ s r : ℝ,
        0 ≤ s → s < δ → max s (δ / 2) < r → r ≤ δ →
        ∀ k l : ℤ, (k : ℝ) = -(δ - r) * m → (l : ℝ) = -(δ - s) * m →
          let p := unaryPerturbationLaw ν h0 c
          ((Measure.pi (fun _ : Fin m => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal /
            ((Measure.pi (fun _ : Fin (m - 1) => p.toMeasure)) {ω | (∑ i, ω i) = l}).toReal ≤
              q ^ ((r - s) * m) := by
  obtain ⟨q, hq0, hq1, N, hN⟩ := local_deviation_ratio_with_positive_denominator
    K ν h0 h1 hhigher ε δ hε hδ hmass hmean
  refine ⟨q, hq0, hq1, N, ?_⟩
  intro m hm c hc s r hs hsδ hr hrδ k l hk hl
  exact (hN m hm c hc s r hs hsδ hr hrδ k l hk hl).2

end CriticalTrees.Optimality
