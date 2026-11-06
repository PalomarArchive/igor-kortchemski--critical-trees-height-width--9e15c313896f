module

public import CriticalTrees.Optimality.StochasticOrderDefs
public import CriticalTrees.Optimality.StochasticOrderForest
public import CriticalTrees.Probability.EggsBasket
public import CriticalTrees.Optimality.StochasticOrderStep
public import Mathlib.Data.Finset.Prod

/-! # Stochastic order of heights under degree skewness

The single-step proof follows the cut-forest route of AD22 Theorem 9. The
helper modules establish the exact reconstruction range and height formulas,
correct the swap multiplicity in class counts, apply the finite basket
comparison, and sum proportional class counts. This module supplies
relabelling invariance and induction along the frozen skewness relation.

The proof uses finite counting throughout. The original counting caveat is
handled by `cutClass_card_mul`, whose multiplicity is independent of the
degree vector and of the height event. No uniform measure or factorial
normalization of the whole tree space is required.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Optimality

theorem SkewStep.sum_eq {n : ℕ} {d e : Fin n → ℕ} (h : SkewStep d e) :
    ∑ k, e k = ∑ k, d k := by
  classical
  obtain ⟨i, j, hij, _, hj, hi', hj', hrest⟩ := h
  have hpoint (k : Fin n) :
      e k + (if k = j then 1 else 0) = d k + (if k = i then 1 else 0) := by
    by_cases hki : k = i
    · subst k
      simp [hi', hij]
    by_cases hkj : k = j
    · subst k
      simpa only [hj', ite_true, ite_eq_right (Ne.symm hij), Nat.add_zero] using
        Nat.sub_add_cancel hj
    simp [hki, hkj, hrest k hki hkj]
  have hs := congrArg (fun f : Fin n → ℕ => ∑ k, f k) (funext hpoint)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hs
  exact Nat.add_right_cancel hs

theorem SkewCover.sum_eq {n : ℕ} {d e : Fin n → ℕ} (h : SkewCover d e) :
    ∑ k, d k = ∑ k, e k := by
  obtain ⟨σ, hσ⟩ := h
  simpa only [Function.comp_apply, Equiv.sum_comp] using hσ.sum_eq

theorem SkewPrecedes.sum_eq {n : ℕ} {d e : Fin n → ℕ} (h : SkewPrecedes d e) :
    ∑ k, d k = ∑ k, e k := by
  induction h with
  | single h => exact h.sum_eq
  | tail _ h ih => exact ih.trans h.sum_eq

private theorem relabel_degree_iff {n : ℕ} (T : LabeledTree n)
    (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (T.relabel σ.symm).degree = d ∘ σ ↔ T.degree = d := by
  constructor
  · intro h
    funext v
    have hv := congrFun h (σ.symm v)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply,
      LabeledTree.degree_relabel] using hv
  · intro h
    funext v
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, h] using
      T.degree_relabel σ.symm (σ v)

/-- Relabelling preserves both the total fibre size and every height event. -/
theorem degreeHeight_card_relabel {n : ℕ} (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (p : ℕ → Prop) [DecidablePred p] :
    ((Law.degreeFinset (d ∘ σ)).filter (fun T => p T.height)).card =
      ((Law.degreeFinset d).filter (fun T => p T.height)).card := by
  classical
  symm
  apply Finset.card_bijective (LabeledTree.relabelEquiv σ.symm)
    (LabeledTree.relabelEquiv σ.symm).bijective
  intro T
  simp only [Finset.mem_filter, Law.degreeFinset, Finset.mem_univ, true_and]
  change (T.degree = d ∧ p T.height) ↔
    ((T.relabel σ.symm).degree = d ∘ σ ∧ p (T.relabel σ.symm).height)
  rw [relabel_degree_iff, LabeledTree.height_relabel]

theorem degreeFinset_card_relabel {n : ℕ} (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (Law.degreeFinset (d ∘ σ)).card = (Law.degreeFinset d).card := by
  simpa using degreeHeight_card_relabel d σ (fun _ => True)

/-- The height CDF depends only on the permutation class of the degrees. -/
theorem degreeHeightCDF_relabel {n : ℕ} (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    degreeHeightCDF (d ∘ σ) t = degreeHeightCDF d t := by
  classical
  unfold degreeHeightCDF
  rw [degreeHeight_card_relabel d σ (fun h => (h : ℝ) ≤ t),
    degreeFinset_card_relabel d σ]

/-- Adding an independent swap bit preserves the actual height CDF, including
empty degree fibres. This removes any need to count swap orbits as having
constant size. -/
theorem degreeHeightCDF_swapAugment {n : ℕ} (d : Fin n → ℕ) (t : ℝ) :
    (((((Law.degreeFinset d) ×ˢ (Finset.univ : Finset Bool)).filter
      (fun Tb => (Tb.1.height : ℝ) ≤ t)).card : ℝ) /
        (((Law.degreeFinset d) ×ˢ (Finset.univ : Finset Bool)).card : ℝ)) =
      degreeHeightCDF d t := by
  classical
  rw [Finset.filter_product_left (fun T : LabeledTree n => (T.height : ℝ) ≤ t),
    Finset.card_product, Finset.card_product]
  simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)

theorem SkewCover.degreeHeightCDF_le {n : ℕ} {d d' : Fin n → ℕ}
    (h : SkewCover d d') (t : ℝ) : degreeHeightCDF d' t ≤ degreeHeightCDF d t := by
  obtain ⟨σ, hσ⟩ := h
  exact (skewStep_degreeHeightCDF hσ t).trans_eq (degreeHeightCDF_relabel d σ t)

-- The totalized CDF makes the proved order valid without the two frozen
-- validity premises. Retain their exact names and types for provider sealing.
set_option linter.unusedVariables false in
/-- AD22 Theorem 9, with the exact frozen degree-sequence and height-CDF
interface. The more skewed sequence has stochastically smaller height. -/
theorem stochastic_order_height {n : ℕ} (hn : 0 < n) (d d' : Fin n → ℕ)
    (hd : ∑ i, d i = n - 1) (hdd' : SkewPrecedes d d') (t : ℝ) :
    degreeHeightCDF d' t ≤ degreeHeightCDF d t := by
  clear hn hd
  induction hdd' with
  | single h => exact h.degreeHeightCDF_le t
  | tail _ h ih => exact (h.degreeHeightCDF_le t).trans ih

end CriticalTrees.Optimality
