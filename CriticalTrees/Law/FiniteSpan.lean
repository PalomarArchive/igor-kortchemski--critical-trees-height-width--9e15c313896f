module

public import CriticalTrees.StableTrees.Scalar.Lattice

/-!
# A finite cutoff determines the offspring lattice

Every element in the ideal of support differences uses only finitely many
support points. Applied to the lattice generator, this gives a cutoff preserving
the lattice for any law whose support is the original support up to that cutoff.
No local limit theorem or finite-moment assumption is used in this argument.
-/

@[expose] public section
namespace CriticalTrees.Law
open StableTrees.Scalar

/-- Differences of positive-mass support points below a common cutoff. -/
def cutoffDiffs (μ : PMF ℕ) (K : ℕ) : Set ℤ :=
  {z | ∃ i j : ℕ, i ≤ K ∧ j ≤ K ∧ μ i ≠ 0 ∧ μ j ≠ 0 ∧ z = (i : ℤ) - j}

theorem cutoffDiffs_mono (μ : PMF ℕ) {K L : ℕ} (hKL : K ≤ L) :
    cutoffDiffs μ K ⊆ cutoffDiffs μ L := by
  rintro z ⟨i, j, hi, hj, hμi, hμj, rfl⟩
  exact ⟨i, j, hi.trans hKL, hj.trans hKL, hμi, hμj, rfl⟩

/-- A finite linear combination of support differences has a finite support cutoff. -/
theorem exists_cutoff_of_mem_span {μ : PMF ℕ} {z : ℤ}
    (hz : z ∈ Ideal.span (supportDiffs μ)) :
    ∃ K : ℕ, z ∈ Ideal.span (cutoffDiffs μ K) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, j, hi, hj, rfl⟩ := hz
    exact ⟨max i j, Ideal.subset_span
      ⟨i, j, le_max_left _ _, le_max_right _ _, hi, hj, rfl⟩⟩
  | zero => exact ⟨0, (Ideal.span _).zero_mem⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨K, hK⟩ := ihx
    obtain ⟨L, hL⟩ := ihy
    exact ⟨max K L, (Ideal.span _).add_mem
      (Ideal.span_mono (cutoffDiffs_mono μ (le_max_left _ _)) hK)
      (Ideal.span_mono (cutoffDiffs_mono μ (le_max_right _ _)) hL)⟩
  | smul a x _ ih =>
    obtain ⟨K, hK⟩ := ih
    exact ⟨K, (Ideal.span _).smul_mem a hK⟩

private theorem span_le_span_singleton_lattice (μ : PMF ℕ) :
    Ideal.span (supportDiffs μ) ≤ Ideal.span {(latticeSpan μ : ℤ)} := by
  rw [Ideal.span_le]
  rintro z ⟨i, j, hi, hj, rfl⟩
  exact Ideal.mem_span_singleton.mpr (latticeSpan_dvd μ hi hj)

/-- The span of a supported sublaw is a multiple of the original span. -/
theorem latticeSpan_dvd_of_support_subset {μ q : PMF ℕ}
    (hq : ∀ j, q j ≠ 0 → μ j ≠ 0) : latticeSpan μ ∣ latticeSpan q := by
  have hsub : supportDiffs q ⊆ supportDiffs μ := by
    rintro z ⟨i, j, hi, hj, rfl⟩
    exact ⟨i, j, hq i hi, hq j hj, rfl⟩
  have hm : (latticeSpan q : ℤ) ∈ Ideal.span {(latticeSpan μ : ℤ)} :=
    span_le_span_singleton_lattice μ
      (Ideal.span_mono hsub (latticeSpan_mem_span q))
  exact Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hm)

/-- For all sufficiently large cutoffs, retaining precisely the support through
the cutoff preserves the entire integer lattice span. -/
theorem exists_cutoff_latticeSpan (μ : PMF ℕ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ q : PMF ℕ,
      (∀ j, q j ≠ 0 ↔ j ≤ K ∧ μ j ≠ 0) → latticeSpan q = latticeSpan μ := by
  obtain ⟨K₀, hK₀⟩ := exists_cutoff_of_mem_span (latticeSpan_mem_span μ)
  refine ⟨K₀, fun K hK q hq => ?_⟩
  apply Nat.dvd_antisymm
  · have hcut : cutoffDiffs μ K₀ ⊆ supportDiffs q := by
      rintro z ⟨i, j, hi, hj, hμi, hμj, rfl⟩
      exact ⟨i, j, (hq i).mpr ⟨hi.trans hK, hμi⟩,
        (hq j).mpr ⟨hj.trans hK, hμj⟩, rfl⟩
    have hm : (latticeSpan μ : ℤ) ∈ Ideal.span {(latticeSpan q : ℤ)} :=
      span_le_span_singleton_lattice q (Ideal.span_mono hcut hK₀)
    exact Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hm)
  · exact latticeSpan_dvd_of_support_subset (fun j hj => ((hq j).mp hj).2)

end CriticalTrees.Law
