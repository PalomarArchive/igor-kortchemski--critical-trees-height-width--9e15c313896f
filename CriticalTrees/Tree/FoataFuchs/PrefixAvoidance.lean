module

public import CriticalTrees.Tree.FoataFuchs.PrefixAvoidanceCounts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exponential avoidance bounds for actual fixed-multiplicity words -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

@[simp] theorem avoidPrefixFinset_zero (d : Fin n → ℕ) (a : Fin n) :
    avoidPrefixFinset d a 0 = Finset.univ := by
  ext w
  simp

theorem avoidPrefix_card_le_pow (d : Fin n → ℕ) (hd : ValidDegree d) (hn : 2 ≤ n)
    (a : Fin n) (L : ℕ) (hL : L ≤ n - 1) :
    ((avoidPrefixFinset d a L).card : ℝ) ≤
      (1 - (d a : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ L * (Fintype.card (WordSpace d) : ℝ) := by
  let N : ℝ := ((n - 1 : ℕ) : ℝ)
  let q : ℝ := 1 - (d a : ℝ) / N
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (show 0 < n - 1 by omega)
  have hq : 0 ≤ q := by
    apply sub_nonneg.mpr
    apply (div_le_one hN).mpr
    dsimp [N]
    exact_mod_cast degree_le_wordLength d hd a
  have hfactor : N * q = N - (d a : ℝ) := by
    dsimp [q]
    field_simp [ne_of_gt hN]
  have hcount : ∀ l : ℕ, l ≤ n - 1 →
      ((avoidPrefixFinset d a l).card : ℝ) ≤ q ^ l * (Fintype.card (WordSpace d) : ℝ) := by
    intro l
    induction l with
    | zero =>
        intro _
        simp only [avoidPrefixFinset_zero, Finset.card_univ, pow_zero, one_mul, le_refl]
    | succ l ih =>
        intro hl
        have hrec : N * ((avoidPrefixFinset d a (l + 1)).card : ℝ) ≤
            (((n - 1 - d a : ℕ) : ℝ)) * ((avoidPrefixFinset d a l).card : ℝ) := by
          dsimp [N]
          exact_mod_cast avoidPrefix_card_recurrence d hd a l (by omega)
        rw [Nat.cast_sub (degree_le_wordLength d hd a)] at hrec
        have hstep : ((avoidPrefixFinset d a (l + 1)).card : ℝ) ≤
            q * ((avoidPrefixFinset d a l).card : ℝ) := by
          apply le_of_mul_le_mul_left (a := N) ?_ hN
          calc
            _ ≤ (N - (d a : ℝ)) * ((avoidPrefixFinset d a l).card : ℝ) := hrec
            _ = _ := by rw [← hfactor, mul_assoc]
        calc
          _ ≤ q * ((avoidPrefixFinset d a l).card : ℝ) := hstep
          _ ≤ q * (q ^ l * (Fintype.card (WordSpace d) : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hq
          _ = _ := by rw [pow_succ]; ring
  exact hcount L hL

theorem avoidPrefix_card_le_exp (d : Fin n → ℕ) (hd : ValidDegree d) (hn : 2 ≤ n)
    (a : Fin n) (L : ℕ) (hL : L ≤ n - 1) :
    ((avoidPrefixFinset d a L).card : ℝ) ≤
      Real.exp (-(d a : ℝ) * (L : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        (Fintype.card (WordSpace d) : ℝ) := by
  let N : ℝ := ((n - 1 : ℕ) : ℝ)
  let q : ℝ := 1 - (d a : ℝ) / N
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (show 0 < n - 1 by omega)
  have hq : 0 ≤ q := by
    apply sub_nonneg.mpr
    apply (div_le_one hN).mpr
    dsimp [N]
    exact_mod_cast degree_le_wordLength d hd a
  have hqexp : q ≤ Real.exp (-(d a : ℝ) / N) := by
    dsimp [q]
    have hx := Real.add_one_le_exp (-(d a : ℝ) / N)
    simpa only [neg_div, sub_eq_add_neg, add_comm] using hx
  have hpower : q ^ L ≤ Real.exp (-(d a : ℝ) * (L : ℝ) / N) := by
    calc
      _ ≤ (Real.exp (-(d a : ℝ) / N)) ^ L := pow_le_pow_left₀ hq hqexp L
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact (avoidPrefix_card_le_pow d hd hn a L hL).trans
    (mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg _))

def avoidPrefixEvent (d : Fin n → ℕ) (a : Fin n) (L : ℕ) : Set (WordSpace d) :=
  {w | ∀ i : Fin (n - 1), i.val < L → w.val i ≠ a}

@[simp] theorem coe_avoidPrefixFinset (d : Fin n → ℕ) (a : Fin n) (L : ℕ) :
    (avoidPrefixFinset d a L : Set (WordSpace d)) = avoidPrefixEvent d a L := by
  ext w
  exact mem_avoidPrefixFinset d a L w

theorem uniformWordLaw_avoidPrefix_eq_card (d : Fin n → ℕ) (a : Fin n) (L : ℕ) :
    uniformWordLaw d (avoidPrefixEvent d a L) =
      ((avoidPrefixFinset d a L).card : ℝ≥0∞) / (Fintype.card (WordSpace d) : ℝ≥0∞) := by
  have hs : (Finset.univ.filter (fun w : WordSpace d => w ∈ avoidPrefixEvent d a L)) =
      avoidPrefixFinset d a L := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_avoidPrefixFinset]
    rfl
  rw [uniformWordLaw, Measure.uniformOfFinset_apply, hs, Finset.card_univ]

theorem uniformWordLaw_avoidPrefix_toReal_le_exp (d : Fin n → ℕ) (hd : ValidDegree d)
    (hn : 2 ≤ n) (a : Fin n) (L : ℕ) (hL : L ≤ n - 1) :
    (uniformWordLaw d (avoidPrefixEvent d a L)).toReal ≤
      Real.exp (-(d a : ℝ) * (L : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  have hcard : 0 < Fintype.card (WordSpace d) := Fintype.card_pos_iff.mpr (wordSpace_nonempty d hd)
  have hcardR : (0 : ℝ) < Fintype.card (WordSpace d) := by exact_mod_cast hcard
  rw [uniformWordLaw_avoidPrefix_eq_card, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  exact (div_le_iff₀ hcardR).mpr (avoidPrefix_card_le_exp d hd hn a L hL)

theorem uniformWordLaw_avoidPrefix_le_exp (d : Fin n → ℕ) (hd : ValidDegree d)
    (hn : 2 ≤ n) (a : Fin n) (L : ℕ) (hL : L ≤ n - 1) :
    uniformWordLaw d (avoidPrefixEvent d a L) ≤
      ENNReal.ofReal (Real.exp (-(d a : ℝ) * (L : ℝ) / ((n - 1 : ℕ) : ℝ))) := by
  have : Nonempty (WordSpace d) := wordSpace_nonempty d hd
  let : IsProbabilityMeasure (uniformWordLaw d) :=
    Probability.isProbabilityMeasure_uniformOfFinset Finset.univ Finset.univ_nonempty
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact uniformWordLaw_avoidPrefix_toReal_le_exp d hd hn a L hL

end CriticalTrees.FoataFuchs
