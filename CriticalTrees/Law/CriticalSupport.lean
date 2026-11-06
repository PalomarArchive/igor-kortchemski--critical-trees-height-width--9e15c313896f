module

public import CriticalTrees.Law.Admissible
public import CriticalTrees.GeneratingFunction

/-!
# The admissible filter for a critical offspring law

Criticality is a finite first moment equal to one. A non-unary critical law
has a positive zero atom and a positive higher atom, so its admissible-size
filter is nontrivial. The deterministic unary law is handled separately.
-/

@[expose] public section
open scoped ENNReal
namespace CriticalTrees.Law

/-- Critical offspring laws have first moment exactly one. -/
def IsCritical (μ : PMF ℕ) : Prop := ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1

/-- The source's nondegenerate critical case necessarily allows leaves. -/
theorem zero_atom_ne_zero_of_critical {μ : PMF ℕ} (hm : IsCritical μ)
    (hne : μ 1 ≠ 1) : μ 0 ≠ 0 := by
  intro h0
  have hmean : ∑' k : ℕ, (k : ℝ≥0∞) * μ.toMeasure {k} ≤ 1 := by
    simpa [PMF.toMeasure_apply_singleton] using (le_of_eq hm)
  have hunary : μ.toMeasure {1} ≠ 1 := by simpa [PMF.toMeasure_apply_singleton] using hne
  have hfix : offspringGF μ.toMeasure 0 = 0 := by
    simpa [offspringGF_zero, PMF.toMeasure_apply_singleton] using h0
  have hbad := eq_one_of_offspringGF_eq μ.toMeasure hmean hunary (by simp) hfix
  exact zero_ne_one hbad

/-- A non-unary critical law has a higher offspring atom. -/
theorem exists_higher_atom_of_critical {μ : PMF ℕ} (hm : IsCritical μ)
    (hne : μ 1 ≠ 1) : ∃ k : ℕ, 2 ≤ k ∧ μ k ≠ 0 := by
  by_contra h
  push Not at h
  apply hne
  rw [IsCritical, tsum_eq_single 1] at hm
  · simpa using hm
  · intro k hk
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk
    · simp [h (k + 2) (by omega)]

/-- Main-result limits are nonvacuous for every nondegenerate critical law. -/
theorem admissibleAtTop_neBot_of_critical {μ : PMF ℕ} (hm : IsCritical μ)
    (hne : μ 1 ≠ 1) : (admissibleAtTop μ).NeBot := by
  obtain ⟨k, hk, hkp⟩ := exists_higher_atom_of_critical hm hne
  exact admissibleAtTop_neBot μ k (by omega) (zero_atom_ne_zero_of_critical hm hne) hkp

end CriticalTrees.Law

namespace CriticalTrees.PlaneTree

/-- Every finite rooted tree has a vertex with no children. -/
theorem zero_mem_degrees (t : PlaneTree) : 0 ∈ t.degrees := by
  by_contra h
  have hlen : t.degrees.length ≤ t.degrees.sum :=
    List.length_le_sum_of_one_le _ (by
      intro k hk
      have hk0 : k ≠ 0 := fun hk0 => h (hk0 ▸ hk)
      omega)
  rw [length_degrees] at hlen
  have hsum := sum_degrees_add_one t
  omega

end CriticalTrees.PlaneTree

namespace CriticalTrees.Law

/-- A deterministic unary offspring law cannot generate a finite tree. -/
theorem sizeMass_eq_zero_of_unary {μ : PMF ℕ} (hunary : μ 1 = 1) (n : ℕ) :
    sizeMass μ n = 0 := by
  have h0 : μ 0 = 0 := by
    have hsupport := (μ.apply_eq_one_iff 1).mp hunary
    by_contra h0
    have hmem : 0 ∈ μ.support := h0
    rw [hsupport] at hmem
    simp at hmem
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  have hw : t.weight μ = 0 :=
    (PlaneTree.weight_eq_zero_iff μ t).mpr ⟨0, PlaneTree.zero_mem_degrees t, h0⟩
  simp [treeMass, hw]

/-- The empty admissible-size limit for the unary law is explicit. -/
theorem admissibleAtTop_eq_bot_of_unary {μ : PMF ℕ} (hunary : μ 1 = 1) :
    admissibleAtTop μ = ⊥ := by
  simp [admissibleAtTop, Admissible, sizeMass_eq_zero_of_unary hunary]

end CriticalTrees.Law
