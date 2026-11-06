module

public import CriticalTrees.Tree.DFS
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-! # Suffix minima and reversed weak records

This is the walk-algebra part of blueprint Lemma 11. The strict first-minimum
assumption removes all earlier indices. Le Gall's general DFS-indexed formula
is proved in Cauchy/MarkedForestDFSHeight, and its application to the artificial
hub in Cauchy/MarkedForestHubDepth. These later modules use the marked-word
splitting API from Cauchy/MarkedForestDecomposition.
-/

@[expose] public section
namespace CriticalTrees

/-- Candidate ancestor indices in the lexicographic height formula. -/
noncomputable def suffixMinimumIndices (xs : List ℤ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range j).filter fun i => ∀ k, i ≤ k → k ≤ j → (xs.take i).sum ≤ (xs.take k).sum

/-- Weak records of the reversed walk `R_j = S_m - S_{m-j}`; time zero is excluded. -/
noncomputable def reversedWeakRecordIndices (xs : List ℤ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 xs.length).filter fun j => ∀ i, i ≤ j →
    xs.sum - (xs.take (xs.length - i)).sum ≤ xs.sum - (xs.take (xs.length - j)).sum

/-- Time reversal identifies suffix minima with positive-time weak records. -/
theorem card_suffixMinimumIndices_eq_reversedWeakRecords (xs : List ℤ) :
    (suffixMinimumIndices xs xs.length).card = (reversedWeakRecordIndices xs).card := by
  classical
  apply Finset.card_bij (fun i _ => xs.length - i)
  · intro i hi
    obtain ⟨hi, hmin⟩ := Finset.mem_filter.mp hi
    have hi := Finset.mem_range.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro j hj
    have hh := hmin (xs.length - j) (by omega) (by omega)
    have he : xs.length - (xs.length - i) = i := by omega
    rw [he]
    omega
  · intro i hi j hj he
    have hi := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  · intro j hj
    obtain ⟨hj, hrec⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj0, hjm⟩ := Finset.mem_Icc.mp hj
    refine ⟨xs.length - j, ?_, by omega⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro k hk hkm
    have hh := hrec (xs.length - k) (by omega)
    have he : xs.length - (xs.length - k) = k := by omega
    rw [he] at hh
    omega

/-- Before the first global minimum, no index is a suffix minimum at the endpoint. -/
theorem suffixMinimumIndices_eq_after_firstMinimum {xs : List ℤ} {r : ℕ}
    (hr : r ≤ xs.length)
    (hfirst : ∀ i < r, (xs.take r).sum < (xs.take i).sum) :
    suffixMinimumIndices xs xs.length =
      (Finset.Ico r xs.length).filter
        (fun i => ∀ k, i ≤ k → k ≤ xs.length → (xs.take i).sum ≤ (xs.take k).sum) := by
  classical
  ext i
  simp only [suffixMinimumIndices, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨⟨?_, hi⟩, hm⟩
    by_contra hn
    have := hfirst i (by omega)
    have := hm r (by omega) hr
    omega
  · rintro ⟨⟨_, hi⟩, hm⟩
    exact ⟨hi, hm⟩

end CriticalTrees
