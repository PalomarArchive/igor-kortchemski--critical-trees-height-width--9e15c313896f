module

public import CriticalTrees.Law.Conditioned
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Explicit admissible sizes

A positive atom at zero and at a positive offspring count gives trees of
arbitrarily large positive mass. This verifies that the admissible-size filter
is nontrivial in this support regime, including periodic offspring laws.
-/

@[expose] public section
open scoped ENNReal
namespace CriticalTrees
namespace PlaneTree

/-- A spine with `k` children at every internal vertex, other children being leaves. -/
def comb (k : ℕ) : ℕ → PlaneTree
  | 0 => leaf
  | h + 1 => node (comb k h :: List.replicate (k - 1) leaf)

@[simp] theorem size_comb (k h : ℕ) (hk : 0 < k) : (comb k h).size = 1 + h * k := by
  induction h with
  | zero => simp [comb]
  | succ h ih =>
    simp only [comb, size_node, List.map_cons, List.map_replicate, size_leaf,
      List.sum_cons, List.sum_replicate, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, ih, Nat.succ_mul]
    omega

theorem weight_comb_ne_zero (p : ℕ → ℝ≥0∞) (k h : ℕ) (hk : 0 < k)
    (h0 : p 0 ≠ 0) (hkp : p k ≠ 0) : (comb k h).weight p ≠ 0 := by
  induction h with
  | zero => simpa [comb] using h0
  | succ h ih =>
    have hlen : (comb k h :: List.replicate (k - 1) leaf).length = k := by
      simp only [List.length_cons, List.length_replicate]
      omega
    rw [comb, weight_node, hlen]
    simp [List.map_replicate, hkp, ih, weight_leaf, h0]

end PlaneTree
namespace Law

/-- Infinitely many positive size classes follow from two positive support atoms. -/
theorem admissible_comb (μ : PMF ℕ) (k h : ℕ) (hk : 0 < k)
    (h0 : μ 0 ≠ 0) (hkp : μ k ≠ 0) : Admissible μ (1 + h * k) := by
  apply pos_iff_ne_zero.mpr
  apply (sizeMass_ne_zero_iff μ _).mpr
  exact ⟨PlaneTree.comb k h, PlaneTree.size_comb k h hk,
    PlaneTree.weight_comb_ne_zero μ k h hk h0 hkp⟩

/-- The admissible sizes are unbounded even when the support is periodic. -/
theorem exists_admissible_ge (μ : PMF ℕ) (k : ℕ) (hk : 0 < k)
    (h0 : μ 0 ≠ 0) (hkp : μ k ≠ 0) (N : ℕ) :
    ∃ n, N ≤ n ∧ Admissible μ n := by
  refine ⟨1 + N * k, ?_, admissible_comb μ k N hk h0 hkp⟩
  have hmul : N ≤ N * k := Nat.le_mul_of_pos_right N hk
  omega

/-- Under the support condition the admissible-size filter is not the bottom filter. -/
theorem admissibleAtTop_neBot (μ : PMF ℕ) (k : ℕ) (hk : 0 < k)
    (h0 : μ 0 ≠ 0) (hkp : μ k ≠ 0) : (admissibleAtTop μ).NeBot := by
  apply Filter.frequently_iff_neBot.mp
  exact Filter.frequently_atTop.mpr (exists_admissible_ge μ k hk h0 hkp)

end Law
end CriticalTrees
