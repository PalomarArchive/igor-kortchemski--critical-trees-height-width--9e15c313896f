module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.Basic.Real.Basic
public import CriticalTrees.Probability.ForestMax
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weak compositions and the stars-and-bars coordinate tail

A weak composition of `m` into `Δ + 1` parts records the number of unary
vertices on each hub path.  This file is independent of the tree
reconstruction: it proves the finite counting and exchangeability ingredients
used by `PrintedRouteHubPaths`.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Optimality

/-- Functions `Fin q → ℕ` with total mass `m`. -/
abbrev WeakComposition (q m : ℕ) := {k : Fin q → ℕ // ∑ i, k i = m}

noncomputable instance (q m : ℕ) : Fintype (WeakComposition q m) :=
  Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin q) m)

/-- Stars and bars, in the binomial form used by the source. -/
theorem card_weakComposition (m Δ : ℕ) :
    Fintype.card (WeakComposition (Δ + 1) m) = (m + Δ).choose Δ := by
  rw [Fintype.card_congr (Sym.equivNatSumOfFintype (Fin (Δ + 1)) m).symm,
    Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show Δ + 1 + m - 1 = m + Δ by omega, Nat.choose_symm_add]

/-- Reparametrizing parts by a permutation gives an equivalence of weak
compositions. -/
noncomputable def WeakComposition.relabel (q m : ℕ) (σ : Equiv.Perm (Fin q)) :
    WeakComposition q m ≃ WeakComposition q m where
  toFun k := ⟨k.val ∘ σ, by simpa only [Function.comp_apply, Equiv.sum_comp] using k.property⟩
  invFun k := ⟨k.val ∘ σ.symm, by
    simpa only [Function.comp_apply, Equiv.sum_comp] using k.property⟩
  left_inv k := by
    apply Subtype.ext
    funext i
    simp
  right_inv k := by
    apply Subtype.ext
    funext i
    simp

@[simp] theorem WeakComposition.relabel_apply {q m : ℕ} (σ : Equiv.Perm (Fin q))
    (k : WeakComposition q m) (i : Fin q) : (relabel q m σ k).val i = k.val (σ i) :=
  rfl

/-- Removing `s` from a distinguished part identifies its tail fibre with
weak compositions of `m - s`. -/
noncomputable def weakCompositionTailEquiv (q m s : ℕ) (a : Fin q) (hs : s ≤ m) :
    {k : WeakComposition q m // s ≤ k.val a} ≃ WeakComposition q (m - s) where
  toFun k := ⟨fun i => k.val.val i - if i = a then s else 0, by
    change (∑ i, (k.val.val i - if i = a then s else 0)) = m - s
    have hpoint (i : Fin q) : k.val.val i =
        (k.val.val i - if i = a then s else 0) + (if i = a then s else 0) := by
      by_cases hi : i = a
      · subst i
        simp only [ite_true]
        exact (Nat.sub_add_cancel k.property).symm
      · simp [hi]
    have hsum := congrArg (fun f : Fin q → ℕ => ∑ i, f i) (funext hpoint)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hsum
    have hdrop : (∑ i, k.val.val i) =
        (∑ i, (k.val.val i - if i = a then s else 0)) + s := by simpa using hsum
    apply Nat.eq_sub_of_add_eq
    exact hdrop.symm.trans k.val.property⟩
  invFun l := ⟨⟨fun i => l.val i + if i = a then s else 0, by
      have hsum : (∑ i, l.val i) + s = m := by omega
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hsum⟩,
    by simp⟩
  left_inv k := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i = a
    · subst i
      simp only [ite_true]
      have hk := k.property
      omega
    · simp [hi]
  right_inv l := by
    apply Subtype.ext
    change (fun i => (l.val i + if i = a then s else 0) -
      (if i = a then s else 0)) = l.val
    funext i
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi]

/-- Exact cardinality of the event that one coordinate is at least `s`. -/
theorem card_weakComposition_coordinate_tail (m Δ s : ℕ) (hs : s ≤ m)
    (a : Fin (Δ + 1)) :
    Fintype.card {k : WeakComposition (Δ + 1) m // s ≤ k.val a} =
      (m - s + Δ).choose Δ := by
  exact (Fintype.card_congr (weakCompositionTailEquiv (Δ + 1) m s a hs)).trans
    (card_weakComposition (m - s) Δ)

/-- Coordinate tails are exchangeable: any permutation carrying `a` to `b`
identifies their fibres. In particular their cardinalities agree. -/
theorem card_weakComposition_coordinate_tail_eq {q m s : ℕ} (a b : Fin q) :
    Fintype.card {k : WeakComposition q m // s ≤ k.val a} =
      Fintype.card {k : WeakComposition q m // s ≤ k.val b} := by
  let σ : Equiv.Perm (Fin q) := Equiv.swap a b
  let E : {k : WeakComposition q m // s ≤ k.val a} ≃
      {k : WeakComposition q m // s ≤ k.val b} :=
    Equiv.subtypeEquiv (WeakComposition.relabel q m σ) (by
      intro k
      simp [σ])
  exact Fintype.card_congr E


/-- The one-step ratio of successive stars-and-bars counts. -/
theorem choose_pred_div_choose (Δ m : ℕ) (hm : 1 ≤ m) :
    (((m - 1 + Δ).choose Δ : ℕ) : ℝ) / ((m + Δ).choose Δ : ℝ) =
      (m : ℝ) / ((m : ℝ) + Δ) := by
  have hnat := Nat.choose_mul_succ_eq (m - 1 + Δ) Δ
  have heq : m - 1 + Δ + 1 = m + Δ := by omega
  rw [heq] at hnat
  simp only [Nat.add_sub_cancel_right] at hnat
  have hreal : (((m - 1 + Δ).choose Δ : ℕ) : ℝ) * ((m : ℝ) + Δ) =
      (((m + Δ).choose Δ : ℕ) : ℝ) * m := by
    exact_mod_cast hnat
  have hc : (0 : ℝ) < ((m + Δ).choose Δ : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left Δ m)
  have hden : (0 : ℝ) < (m : ℝ) + Δ := by positivity
  field_simp [ne_of_gt hc, ne_of_gt hden]
  nlinarith

/-- Iterating the one-step ratio bounds a coordinate-tail probability by the
stated power, with `m` counting unary labels and `Δ` counting hub children. -/
theorem choose_tail_div_le (m Δ s : ℕ) (hs : s ≤ m) :
    (((m - s + Δ).choose Δ : ℕ) : ℝ) / ((m + Δ).choose Δ : ℝ) ≤
      (((m : ℝ) + 1) / ((m : ℝ) + Δ + 1)) ^ s := by
  induction s generalizing m with
  | zero =>
    have hc : (0 : ℝ) < (((m + Δ).choose Δ : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left Δ m)
    rw [Nat.sub_zero, pow_zero, div_self (ne_of_gt hc)]
  | succ s ih =>
    have hm : 1 ≤ m := by omega
    have hsm : s ≤ m - 1 := by omega
    have hsub : m - (s + 1) = m - 1 - s := by omega
    rw [hsub]
    have hih := ih (m - 1) hsm
    let A : ℝ := (((m - 1 - s + Δ).choose Δ : ℕ) : ℝ)
    let C : ℝ := (((m - 1 + Δ).choose Δ : ℕ) : ℝ)
    let D : ℝ := (((m + Δ).choose Δ : ℕ) : ℝ)
    have hC : 0 < C := by
      dsimp [C]
      exact_mod_cast Nat.choose_pos (Nat.le_add_left Δ (m - 1))
    have hD : 0 < D := by
      dsimp [D]
      exact_mod_cast Nat.choose_pos (Nat.le_add_left Δ m)
    have hfactor : A / D = (A / C) * (C / D) := by field_simp
    have hratio : C / D = (m : ℝ) / ((m : ℝ) + Δ) := by
      exact choose_pred_div_choose Δ m hm
    have hfac0 : 0 ≤ (m : ℝ) / ((m : ℝ) + Δ) := by positivity
    have hfac1 : (m : ℝ) / ((m : ℝ) + Δ) ≤
        ((m : ℝ) + 1) / ((m : ℝ) + Δ + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (m : ℝ) * ((m : ℝ) + Δ + 1) =
            ((m : ℝ) + 1) * ((m : ℝ) + Δ) - Δ := by ring
        _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + Δ) :=
          sub_le_self _ (Nat.cast_nonneg Δ)
    have hb0 (r : ℕ) : 0 ≤ ((r : ℝ) + 1) / ((r : ℝ) + Δ + 1) := by positivity
    have hbmono : (((m - 1 : ℕ) : ℝ) + 1) / (((m - 1 : ℕ) : ℝ) + Δ + 1) ≤
        ((m : ℝ) + 1) / ((m : ℝ) + Δ + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hmcast]
      calc
        (((m : ℝ) - 1) + 1) * ((m : ℝ) + Δ + 1) =
            ((m : ℝ) + 1) * (((m : ℝ) - 1) + Δ + 1) - Δ := by ring
        _ ≤ ((m : ℝ) + 1) * (((m : ℝ) - 1) + Δ + 1) :=
          sub_le_self _ (Nat.cast_nonneg Δ)
    have hpow := pow_le_pow_left₀ (hb0 (m - 1)) hbmono s
    change A / D ≤ _
    rw [hfactor, hratio]
    calc
      (A / C) * ((m : ℝ) / ((m : ℝ) + Δ)) ≤
          ((((m - 1 : ℕ) : ℝ) + 1) / (((m - 1 : ℕ) : ℝ) + Δ + 1)) ^ s *
            ((m : ℝ) / ((m : ℝ) + Δ)) :=
        mul_le_mul_of_nonneg_right hih hfac0
      _ ≤ ((((m - 1 : ℕ) : ℝ) + 1) / (((m - 1 : ℕ) : ℝ) + Δ + 1)) ^ s *
            (((m : ℝ) + 1) / ((m : ℝ) + Δ + 1)) :=
        mul_le_mul_of_nonneg_left hfac1 (pow_nonneg (hb0 (m - 1)) s)
      _ ≤ (((m : ℝ) + 1) / ((m : ℝ) + Δ + 1)) ^ s *
            (((m : ℝ) + 1) / ((m : ℝ) + Δ + 1)) := by
        exact mul_le_mul_of_nonneg_right hpow (hb0 m)
      _ = (((m : ℝ) + 1) / ((m : ℝ) + Δ + 1)) ^ (s + 1) := by
        rw [pow_succ]

/-- The same coordinate-tail estimate in the source's normalization
`n = m + Δ + 1`. -/
theorem choose_tail_div_le_one_sub (m Δ s : ℕ) (hs : s ≤ m) :
    (((m - s + Δ).choose Δ : ℕ) : ℝ) / ((m + Δ).choose Δ : ℝ) ≤
      (1 - (Δ : ℝ) / ((m : ℝ) + Δ + 1)) ^ s := by
  apply (choose_tail_div_le m Δ s hs).trans_eq
  congr 1
  have hden : (0 : ℝ) < (m : ℝ) + Δ + 1 := by positivity
  field_simp
  ring


/-- At the printed logarithmic threshold, the geometric factor is at most
`n⁻²`. -/
theorem one_sub_div_pow_ceil_two_mul_log_le {n Δ : ℕ}
    (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) (hΔn : Δ ≤ n) :
    let s : ℕ := Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ))
    (1 - (Δ : ℝ) / (n : ℝ)) ^ s ≤ (n : ℝ) ^ (-2 : ℤ) := by
  dsimp only
  have hnpos : (0 : ℝ) < n := by positivity
  have hΔpos : (0 : ℝ) < Δ := by positivity
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlogpow : Real.log ((n : ℝ) ^ 2) = 2 * Real.log n := by
    simp
  have hp0 : 0 ≤ (Δ : ℝ) / (n : ℝ) := by positivity
  have hp1 : (Δ : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    exact_mod_cast hΔn
  let x : ℝ := 2 * (n : ℝ) * Real.log n / (Δ : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hsx : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have hsp : 2 * Real.log n ≤ (Nat.ceil x : ℝ) * ((Δ : ℝ) / (n : ℝ)) := by
    have hid : x * ((Δ : ℝ) / (n : ℝ)) = 2 * Real.log n := by
      dsimp [x]
      field_simp [ne_of_gt hnpos, ne_of_gt hΔpos]
    rw [← hid]
    exact mul_le_mul_of_nonneg_right hsx hp0
  have hpow := Probability.one_sub_pow_le_exp hp1 (Nat.ceil x)
  apply hpow.trans
  rw [show (n : ℝ) ^ (-2 : ℤ) = Real.exp (-2 * Real.log n) by
    rw [zpow_neg, show -2 * Real.log n = -(2 * Real.log n) by ring,
      ← hlogpow, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    rfl]
  apply Real.exp_le_exp.mpr
  have := neg_le_neg hsp
  simpa only [neg_mul] using neg_le_neg hsp


/-- Height of the path model: the root-to-hub part, one hub edge, and the
longest hub-to-leaf part. -/
noncomputable def weakCompositionPathHeight {Δ m : ℕ}
    (k : WeakComposition (Δ + 1) m) : ℕ :=
  k.val 0 + 1 + (Finset.univ.erase (0 : Fin (Δ + 1))).sup k.val

/-- If the path-model height exceeds `2*s+1`, some part has size at least
`s`.  Its counting measure is bounded by the coordinate-tail union bound. -/
theorem weakComposition_height_tail_measure (m Δ s : ℕ) (hs : s ≤ m) :
    (((Finset.univ.filter fun k : WeakComposition (Δ + 1) m =>
      2 * s + 1 < weakCompositionPathHeight k).card : ℕ) : ℝ) /
        ((m + Δ).choose Δ : ℝ) ≤
      (Δ + 1 : ℝ) * (1 - (Δ : ℝ) / ((m : ℝ) + Δ + 1)) ^ s := by
  classical
  let W := WeakComposition (Δ + 1) m
  let B : Finset W := Finset.univ.filter fun k => 2 * s + 1 < weakCompositionPathHeight k
  let A : Fin (Δ + 1) → Finset W := fun a => Finset.univ.filter fun k => s ≤ k.val a
  have hB : B ⊆ Finset.univ.biUnion A := by
    intro k hk
    rw [Finset.mem_biUnion]
    have hkheight := (Finset.mem_filter.mp hk).2
    by_contra h
    push Not at h
    have hsmall : ∀ a, k.val a < s := by simpa [A] using h
    have hroot : k.val 0 ≤ s - 1 := by have := hsmall 0; omega
    have hrest : ∀ a ∈ Finset.univ.erase (0 : Fin (Δ + 1)), k.val a ≤ s - 1 := by
      intro a ha
      have := hsmall a
      omega
    have hsup := Finset.sup_le hrest
    dsimp [weakCompositionPathHeight] at hkheight
    omega
  have hcardB : B.card ≤ ∑ a : Fin (Δ + 1), (A a).card := by
    exact (Finset.card_le_card hB).trans Finset.card_biUnion_le
  have hsum : ∑ a : Fin (Δ + 1), (A a).card = (Δ + 1) * (m - s + Δ).choose Δ := by
    calc
      _ = (Finset.univ : Finset (Fin (Δ + 1))).card • (m - s + Δ).choose Δ := by
        apply Finset.sum_eq_card_nsmul
        intro a _
        have hfiber := card_weakComposition_coordinate_tail m Δ s hs a
        simpa [A, W, Fintype.card_subtype] using hfiber
      _ = _ := by simp [Nat.mul_comm]
  have hcard : B.card ≤ (Δ + 1) * (m - s + Δ).choose Δ := by
    exact hcardB.trans_eq hsum
  have hden : (0 : ℝ) < (m + Δ).choose Δ := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left Δ m)
  change ((B.card : ℕ) : ℝ) / ((m + Δ).choose Δ : ℝ) ≤ _
  calc
    ((B.card : ℕ) : ℝ) / ((m + Δ).choose Δ : ℝ) ≤
        (((Δ + 1) * (m - s + Δ).choose Δ : ℕ) : ℝ) / ((m + Δ).choose Δ : ℝ) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact_mod_cast hcard
    _ = (Δ + 1 : ℝ) * ((((m - s + Δ).choose Δ : ℕ) : ℝ) /
        ((m + Δ).choose Δ : ℝ)) := by
      push_cast
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (choose_tail_div_le_one_sub m Δ s hs)
        (by positivity : (0 : ℝ) ≤ Δ + 1)

/-- The printed logarithmic specialization of the path-model tail bound. -/
theorem weakComposition_height_tail_ceil (n m Δ : ℕ)
    (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) (hΔn : Δ ≤ n)
    (hnm : n = m + Δ + 1) (hs : Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ)) ≤ m) :
    (((Finset.univ.filter fun k : WeakComposition (Δ + 1) m =>
      2 * Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ)) + 1 <
        weakCompositionPathHeight k).card : ℕ) : ℝ) /
        ((m + Δ).choose Δ : ℝ) ≤
      (Δ + 1 : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
  have hbound := weakComposition_height_tail_measure m Δ
    (Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ))) hs
  have hpow := one_sub_div_pow_ceil_two_mul_log_le hn hΔ hΔn
  have hnreal : (n : ℝ) = (m : ℝ) + Δ + 1 := by exact_mod_cast hnm
  calc
    _ ≤ (Δ + 1 : ℝ) * (1 - (Δ : ℝ) / ((m : ℝ) + Δ + 1)) ^
        Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ)) := hbound
    _ = (Δ + 1 : ℝ) * (1 - (Δ : ℝ) / (n : ℝ)) ^
        Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ)) := by rw [hnreal]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end CriticalTrees.Optimality
