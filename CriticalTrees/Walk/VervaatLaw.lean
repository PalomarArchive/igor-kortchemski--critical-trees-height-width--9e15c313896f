module

public import CriticalTrees.Walk.VervaatEndpoint
public import CriticalTrees.LocallyFinite.ExcursionLaw

/-!
# Vervaat pushforward of the conditional bridge law

The transform is evaluated only on actual bridge words. Its event definition
therefore does not choose an arbitrary value on words outside its domain.
The equality below holds for every word event, including null conditioning.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalTrees

private theorem rotate_complement {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.rotate i).rotate ((l.length - i) % l.length) = l := by
  rw [List.rotate_rotate]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · rw [Nat.mod_eq_of_lt (by omega), show i + (l.length - i) = l.length by omega,
      List.rotate_length]

/-- Vervaat transformation forgets the arbitrary cyclic shift of a tree code. -/
theorem vervaatWord_shiftMap (t : PlaneTree) {n : ℕ} (ht : t.size = n) (i : Fin n) :
    vervaatWord (PlaneTree.shiftMap n (⟨t, ht⟩, i)) = t.increments := by
  have hlen : t.increments.length = n := by rw [PlaneTree.length_increments, ht]
  have hcomp := rotate_complement t.increments (i := (i : ℕ)) (by rw [hlen]; exact i.isLt)
  simp only [hlen] at hcomp
  have hgood : (n - (i : ℕ)) % n < n ∧
      IsTreeExcursion ((t.increments.rotate i).rotate ((n - (i : ℕ)) % n)) :=
    ⟨Nat.mod_lt _ (Fin.pos i), by rw [hcomp]; exact PlaneTree.isTreeExcursion_increments t⟩
  have hindex : (vervaatIndex (PlaneTree.shiftMap n (⟨t, ht⟩, i))).val =
      (n - (i : ℕ)) % n :=
    (exists_unique_rotate_isTreeExcursion (PlaneTree.shiftMap n (⟨t, ht⟩, i)).property).unique
      ⟨(vervaatIndex _).isLt, isTreeExcursion_vervaatWord _⟩ hgood
  change (t.increments.rotate i).rotate (vervaatIndex (PlaneTree.shiftMap n (⟨t, ht⟩, i))) = _
  rw [hindex, hcomp]

/-- The inverse image of a word event under Vervaat, restricted to its bridge domain. -/
def vervaatEvent (n : ℕ) (A : Set (List ℤ)) : Set (Fin n → ℕ) :=
  {ω | ∃ h : stepWord ω ∈ bridgeWords n, vervaatWord ⟨stepWord ω, h⟩ ∈ A}

theorem countsOfWord_rotate_mem_vervaatEvent_iff (t : PlaneTree) {n : ℕ}
    (ht : t.size = n) (i : Fin n) (A : Set (List ℤ)) :
    countsOfWord n (t.increments.rotate i) ∈ vervaatEvent n A ↔ t.increments ∈ A := by
  have hword : stepWord (countsOfWord n (t.increments.rotate i)) = t.increments.rotate i :=
    stepWord_countsOfWord (by simp [PlaneTree.length_increments, ht])
      (fun a ha => PlaneTree.neg_one_le_increment t (List.mem_rotate.mp ha))
  have hx : stepWord (countsOfWord n (t.increments.rotate i)) ∈ bridgeWords n := by
    rw [hword]
    exact (PlaneTree.shiftMap n (⟨t, ht⟩, i)).property
  have hsub (h : stepWord (countsOfWord n (t.increments.rotate i)) ∈ bridgeWords n) :
      (⟨stepWord (countsOfWord n (t.increments.rotate i)), h⟩ : bridgeWords n) =
        PlaneTree.shiftMap n (⟨t, ht⟩, i) := Subtype.ext hword
  constructor
  · rintro ⟨h, hA⟩
    rwa [hsub h, vervaatWord_shiftMap t ht i] at hA
  · intro hA
    refine ⟨hx, ?_⟩
    rwa [hsub hx, vervaatWord_shiftMap t ht i]

/-- DFS exploration-word events under the conditioned tree law equal excursion events. -/
theorem cond_pi_countExcursions_word_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (A : Set (List ℤ)) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n] (stepWord ⁻¹' A) =
      ∑' t : {t : PlaneTree // t.size = n},
        (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent n] {t.1.toLocallyFinite} *
          Set.indicator A 1 t.1.increments := by
  rw [cond_pi_countExcursions_apply_eq_tsum]
  apply tsum_congr
  intro t
  have hpre : countsOfWord n t.val.increments ∈ stepWord ⁻¹' A ↔ t.val.increments ∈ A := by
    change stepWord (countsOfWord n t.val.increments) ∈ A ↔ _
    rw [stepWord_countsOfWord_increments t.val t.property]
  by_cases ha : t.val.increments ∈ A
  · rw [Set.indicator_of_mem (hpre.mpr ha), Set.indicator_of_mem ha]
    simp only [Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt hpre.mp ha), Set.indicator_of_notMem ha]

/-- The Vervaat image of the iid bridge conditioned to end at -1 is exactly
its first-passage excursion law. This is the conditional identity in `prop:GWRW`.
The probability statement is valid for every event, not only single paths. -/
theorem cond_bridge_vervaat_eq_excursion (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Set (List ℤ)) :
    (Measure.pi fun _ : Fin n => μ)[|countBridges n] (vervaatEvent n A) =
      (Measure.pi fun _ : Fin n => μ)[|countExcursions n] (stepWord ⁻¹' A) := by
  classical
  rw [cond_pi_countBridges_apply_eq_tsum, ENNReal.tsum_prod',
    cond_pi_countExcursions_word_event]
  apply tsum_congr
  intro t
  have hind (i : Fin n) :
      Set.indicator (vervaatEvent n A) (1 : (Fin n → ℕ) → ℝ≥0∞)
          (countsOfWord n (t.val.increments.rotate i)) =
        Set.indicator A (1 : List ℤ → ℝ≥0∞) t.val.increments := by
    by_cases ha : t.val.increments ∈ A
    · rw [Set.indicator_of_mem
        ((countsOfWord_rotate_mem_vervaatEvent_iff t.val t.property i A).mpr ha),
        Set.indicator_of_mem ha]
      rfl
    · rw [Set.indicator_of_notMem
        (mt (countsOfWord_rotate_mem_vervaatEvent_iff t.val t.property i A).mp ha),
        Set.indicator_of_notMem ha]
  have hn : (n : ℝ≥0∞) ≠ 0 := by
    have hp := PlaneTree.size_pos t.val
    have heq := t.property
    have hn' : n ≠ 0 := by omega
    exact_mod_cast hn'
  have hcancel : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top n)
  simp_rw [hind]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]

end CriticalTrees
