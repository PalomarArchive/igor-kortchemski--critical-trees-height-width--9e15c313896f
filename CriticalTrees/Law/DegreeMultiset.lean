module

public import CriticalTrees.Law.Conditioned
public import CriticalTrees.LocallyFinite.BridgeLaw
public import Mathlib.Data.Multiset.Defs

/-!
# Degrees of a size-conditioned Bienaymé tree

The full multiset law is the iid offspring multiset conditioned on the sum
being one less than the size. This is `rk:degrees` in `cauchy_revision.tex`.
The theorem includes inadmissible sizes, where both measures are zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalTrees

/-- Recover the list of offspring counts from a valid step word. -/
theorem ofFn_countsOfWord_eq_map {n : ℕ} {x : List ℤ} (hlen : x.length = n)
    (hge : ∀ a ∈ x, -1 ≤ a) :
    List.ofFn (countsOfWord n x) = x.map (fun a => (a + 1).toNat) := by
  obtain ⟨ω, rfl⟩ := exists_stepWord_eq_of_entries hlen hge
  rw [countsOfWord_stepWord]
  simp only [stepWord, List.map_ofFn]
  congr 1
  funext i
  simp

/-- Rotating the exploration word does not change its multiset of offspring counts. -/
theorem degreeMultiset_countsOfWord_rotate (t : PlaneTree) {n : ℕ} (ht : t.size = n)
    (i : Fin n) :
    (List.ofFn (countsOfWord n (t.increments.rotate i)) : Multiset ℕ) =
      (t.degrees : Multiset ℕ) := by
  rw [ofFn_countsOfWord_eq_map
    (by simp [PlaneTree.length_increments, ht])
    (fun a ha => PlaneTree.neg_one_le_increment t (List.mem_rotate.mp ha)), List.map_rotate]
  have hmap : t.increments.map (fun a : ℤ => (a + 1).toNat) = t.degrees := by
    simp [PlaneTree.increments, List.map_map, Function.comp_def]
  rw [hmap]
  exact Multiset.coe_eq_coe.mpr (List.rotate_perm _ _)

namespace Law

/-- Event probabilities of the public finite law as a sum over the exact size fiber. -/
theorem sizeLaw_apply_eq_tsum_size (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    sizeLaw μ n A = ∑' t : {t : PlaneTree // t.size = n},
      (t.val.weight μ / sizeMass μ n) * Set.indicator A 1 t.val := by
  classical
  rw [← Measure.tsum_indicator_apply_singleton (sizeLaw μ n) A
    (Set.to_countable A).measurableSet]
  calc
    (∑' t : PlaneTree, Set.indicator A (fun t => sizeLaw μ n {t}) t) =
        ∑' t : PlaneTree, Set.indicator {t : PlaneTree | t.size = n}
          (fun t => (t.weight μ / sizeMass μ n) * Set.indicator A 1 t) t := by
      apply tsum_congr
      intro t
      by_cases ht : t.size = n <;> by_cases ha : t ∈ A <;>
        simp [Set.indicator, sizeLaw_singleton, treeMass, ht, ha]
    _ = _ := (tsum_subtype {t : PlaneTree | t.size = n}
      (fun t => (t.weight μ / sizeMass μ n) * Set.indicator A 1 t)).symm

/-- `rk:degrees`: the entire multiset of degrees has the iid offspring multiset
law conditioned to sum to `n-1`. No degree ordering is asserted to be iid. -/
theorem degree_multiset_law (μ : PMF ℕ) (n : ℕ) (A : Set (Multiset ℕ)) :
    sizeLaw μ n {t : PlaneTree | (t.degrees : Multiset ℕ) ∈ A} =
      (ProbabilityTheory.cond (Measure.pi fun _ : Fin n => μ.toMeasure)
        (countBridges n))
        {ω : Fin n → ℕ | (List.ofFn ω : Multiset ℕ) ∈ A} := by
  classical
  rw [sizeLaw_apply_eq_tsum_size,
    cond_pi_countBridges_apply_eq_tsum μ.toMeasure, ENNReal.tsum_prod']
  apply tsum_congr
  intro t
  have hatom :
      (LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.sizeEvent n]
        {t.val.toLocallyFinite} = t.val.weight μ / sizeMass μ n := by
    have hμ : (fun d : ℕ => μ.toMeasure {d}) = μ := by
      funext d
      exact μ.toMeasure_apply_singleton d (measurableSet_singleton d)
    rw [LocallyFinite.cond_sizeEvent_singleton, ite_eq_left t.property,
      ← sizeMass_eq_bienayme, hμ]
  have hindicator (i : Fin n) :
      Set.indicator {ω : Fin n → ℕ | (List.ofFn ω : Multiset ℕ) ∈ A}
          (1 : (Fin n → ℕ) → ℝ≥0∞)
          (countsOfWord n (t.val.increments.rotate i)) =
        Set.indicator {s : PlaneTree | (s.degrees : Multiset ℕ) ∈ A}
          (1 : PlaneTree → ℝ≥0∞) t.val := by
    simp [Set.indicator, degreeMultiset_countsOfWord_rotate t.val t.property i]
  have hn : (n : ℝ≥0∞) ≠ 0 := by
    have hpos := PlaneTree.size_pos t.val
    have hsize := t.property
    have hn' : n ≠ 0 := by omega
    exact_mod_cast hn'
  have hcancel : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top n)
  symm
  simp_rw [hatom, hindicator]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]

end Law
end CriticalTrees
