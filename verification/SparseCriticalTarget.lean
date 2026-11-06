module

import CriticalTrees
open MeasureTheory Filter
open scoped Topology
set_option pp.funBinderTypes true
-- Source prop:largedegree, including the strict threshold and admissible-size filter.
#check (∀ f : ℕ → ℝ, Tendsto f atTop atTop →
  ∃ μ : PMF ℕ, CriticalTrees.Law.IsCritical μ ∧
    Filter.limsup (fun n : ℕ =>
      (CriticalTrees.Law.sizeLaw μ n
        {t : CriticalTrees.PlaneTree | (n : ℝ) / f n < (t.maxDegree : ℝ)}).toReal)
      (CriticalTrees.Law.admissibleAtTop μ) = 1)
-- Stronger constructive witness for the proof, not extra premises on the source result.
#check (∀ f : ℕ → ℝ, Tendsto f atTop atTop →
  ∃ μ : PMF ℕ, CriticalTrees.Law.IsCritical μ ∧ μ 0 ≠ 0 ∧ μ 1 ≠ 0 ∧
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, CriticalTrees.Law.Admissible μ (n i)) ∧
      Tendsto (fun i : ℕ =>
        (CriticalTrees.Law.sizeLaw μ (n i)
          {t : CriticalTrees.PlaneTree | ((n i : ℕ) : ℝ) / f (n i) < (t.maxDegree : ℝ)}).toReal)
        atTop (𝓝 1))
#print CriticalTrees.Law.IsCritical
#print CriticalTrees.Law.admissibleAtTop
#print CriticalTrees.Law.sizeLaw
#check @CriticalTrees.Law.admissible_comb
