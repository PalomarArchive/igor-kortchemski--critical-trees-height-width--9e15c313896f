module

public import CriticalTrees.Tree.FoataFuchs.EncodeBijection
public import CriticalTrees.Tree.FoataFuchs.WordMeasure
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Counting Foata--Fuchs words and fixed-degree labelled trees

The word count is obtained by orbit--stabilizer for the action of permutations
of positions. The tree counts then follow from the concrete Foata--Fuchs
bijection.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

private theorem card_occurrences {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → Fin n) (i : Fin n) :
    Fintype.card {j : α // w j = i} =
      (Finset.univ.filter (fun j : α => w j = i)).card := by
  classical
  rw [← Fintype.card_coe (Finset.univ.filter (fun j : α => w j = i))]
  exact Fintype.card_congr
    { toFun := fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      invFun := fun j => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := by intro j; apply Subtype.ext; rfl
      right_inv := by intro j; apply Subtype.ext; rfl }

private theorem card_word_occurrences (d : Fin n → ℕ) (w : WordSpace d) (i : Fin n) :
    Fintype.card {j : Fin (n - 1) // w.1 j = i} = d i := by
  rw [card_occurrences, w.2 i]

private noncomputable def permOfWordCounts (d : Fin n → ℕ) (w v : WordSpace d) :
    Equiv.Perm (Fin (n - 1)) :=
  Equiv.ofFiberEquiv (f := v.1) (g := w.1) fun i => Fintype.equivOfCardEq <|
    (card_word_occurrences d v i).trans (card_word_occurrences d w i).symm

private theorem permOfWordCounts_apply (d : Fin n → ℕ) (w v : WordSpace d)
    (j : Fin (n - 1)) : w.1 (permOfWordCounts d w v j) = v.1 j := by
  unfold permOfWordCounts
  exact Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq <|
    (card_word_occurrences d v i).trans (card_word_occurrences d w i).symm) j

private noncomputable def permuted_word_mem (d : Fin n → ℕ) (w : WordSpace d)
    (e : Equiv.Perm (Fin (n - 1))) : WordSpace d := by
  refine ⟨w.1 ∘ e, ?_⟩
  intro i
  rw [← card_occurrences, ← card_word_occurrences d w i]
  exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := fun j => w.1 j = i) e)

private noncomputable def wordSpaceOrbitEquiv (d : Fin n → ℕ) (w : WordSpace d) :
    WordSpace d ≃
      MulAction.orbit (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ w.1 :=
  Equiv.ofBijective
    (fun v : WordSpace d => ⟨v.1, by
      refine ⟨DomMulAct.mk (permOfWordCounts d w v), ?_⟩
      funext j
      exact permOfWordCounts_apply d w v j⟩)
    ⟨by
      intro u v huv
      apply Subtype.ext
      exact congrArg (fun z : MulAction.orbit (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ w.1 => z.1) huv,
     by
      intro v
      rcases v.2 with ⟨e, he⟩
      let w' := permuted_word_mem d w (DomMulAct.mk.symm e)
      have hw' : w'.1 = (e • w.1 : Fin (n - 1) → Fin n) := rfl
      refine ⟨w', ?_⟩
      apply Subtype.ext
      exact hw'.trans he⟩

/-- The number of words with the prescribed multiplicities is the multinomial
coefficient, in its factorial-product form. -/
theorem card_wordSpace (d : Fin n → ℕ) (hd : ValidDegree d) :
    Fintype.card (WordSpace d) * ∏ i, (d i).factorial = (n - 1).factorial := by
  classical
  let _ : Fintype (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ :=
    Fintype.ofEquiv _ DomMulAct.mk
  let w : WordSpace d := Classical.choice (wordSpace_nonempty d hd)
  let _ : Fintype (MulAction.stabilizer (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ w.1) :=
    Fintype.ofFinite _
  have hstab :
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ w.1) =
        ∏ i, (d i).factorial := by
    rw [← Nat.card_eq_fintype_card]
    calc
      Nat.card (MulAction.stabilizer (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ w.1) =
          Nat.card {e : Equiv.Perm (Fin (n - 1)) // w.1 ∘ e = w.1} :=
        Nat.card_congr (Equiv.subtypeEquiv DomMulAct.mk.symm fun _ =>
          DomMulAct.mem_stabilizer_iff)
      _ = ∏ i, (Fintype.card {j : Fin (n - 1) // w.1 j = i}).factorial := by
        rw [Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
      _ = ∏ i, (d i).factorial := by
        exact Finset.prod_congr rfl fun i _ => by rw [card_word_occurrences d w i]
  calc
    Fintype.card (WordSpace d) * ∏ i, (d i).factorial =
        Fintype.card (MulAction.orbit (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ w.1) *
          Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ w.1) := by
      rw [← Fintype.card_congr (wordSpaceOrbitEquiv d w), hstab]
    _ = Fintype.card (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ :=
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group _ _
    _ = (n - 1).factorial := by
      calc
        Fintype.card (Equiv.Perm (Fin (n - 1)))ᵈᵐᵃ =
            Fintype.card (Equiv.Perm (Fin (n - 1))) :=
          Fintype.card_congr DomMulAct.mk.symm
        _ = (n - 1).factorial := by
          rw [Fintype.card_perm, Fintype.card_fin]

/-- The number of fixed-degree words is `Nat.multinomial` of the degree vector. -/
theorem card_wordSpace_eq_multinomial (d : Fin n → ℕ) (hd : ValidDegree d) :
    Fintype.card (WordSpace d) = Nat.multinomial Finset.univ d := by
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos (fun i _ => Nat.factorial_pos (d i)))
  calc
    (∏ i, (d i).factorial) * Fintype.card (WordSpace d) = (n - 1).factorial := by
      rw [mul_comm]
      exact card_wordSpace d hd
    _ = (∏ i, (d i).factorial) * Nat.multinomial Finset.univ d := by
      rw [Nat.multinomial_spec]
      congr 1
      change (∑ i : Fin n, d i) + 1 = n at hd
      omega

/-- The seven-label example from the manuscript has sixty admissible words. -/
theorem card_wordSpace_example :
    Fintype.card (WordSpace (n := 7) ![1, 3, 2, 0, 0, 0, 0]) = 60 := by
  classical
  rw [card_wordSpace_eq_multinomial _ (by
    norm_num [ValidDegree, Fin.sum_univ_succ])]
  norm_num [Nat.multinomial, Fin.sum_univ_succ, Fin.prod_univ_succ]

/-- The fixed-degree labelled tree fibre has the same multinomial count. -/
theorem card_degreeFiber (d : Fin n → ℕ) (hd : ValidDegree d) :
    Nat.card (Compression.DegreeFiber d) * ∏ i, (d i).factorial = (n - 1).factorial := by
  have h := card_wordSpace d hd
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (wordTreeEquiv d hd)] at h
  exact h

/-- The corresponding finite set of labelled trees has the same factorial count. -/
theorem card_degreeFinset (d : Fin n → ℕ) (hd : ValidDegree d) :
    (Law.degreeFinset d).card * ∏ i, (d i).factorial = (n - 1).factorial := by
  have hinj : Function.Injective (fun w : WordSpace d => (decode d hd w).val) := by
    intro w v h
    apply (wordTreeEquiv d hd).injective
    exact Subtype.ext h
  classical
  rw [← card_wordSpace d hd, ← image_univ_decode d hd,
    Finset.card_image_of_injective _ hinj, Finset.card_univ]

end CriticalTrees.FoataFuchs
