module

public import CriticalTrees.Optimality.StochasticOrder
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.IntervalCases

/-! # The printed skew-reduction route for the optimality upper bound

This file retains the source's elementary reduction to a degree vector with one
hub and all other entries zero or one.  A transfer is witnessed by
`SkewCover old new`; this orientation agrees with `SkewPrecedes old new`.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Optimality

/-- The strict measure used by the source's un-skewing iteration. -/
def skewSquareEnergy {n : ℕ} (d : Fin n → ℕ) : ℕ := ∑ i, d i ^ 2

/-- Reduce entry `j` by one and increase entry `i` by one. -/
def skewTransfer {n : ℕ} (d : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  Function.update (Function.update d i (d i + 1)) j (d j - 1)

@[simp] theorem skewTransfer_left {n : ℕ} (d : Fin n → ℕ) {i j : Fin n}
    (hij : i ≠ j) : skewTransfer d i j i = d i + 1 := by
  simp [skewTransfer, hij]

@[simp] theorem skewTransfer_right {n : ℕ} (d : Fin n → ℕ) (i j : Fin n) :
    skewTransfer d i j j = d j - 1 := by
  simp [skewTransfer]

theorem skewTransfer_other {n : ℕ} (d : Fin n → ℕ) {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) : skewTransfer d i j k = d k := by
  simp [skewTransfer, hki, hkj]

/-- A transfer from a zero entry to an entry of degree at least two is one
covering step in the un-skewing direction. -/
theorem skewCover_skewTransfer {n : ℕ} (d : Fin n → ℕ) {i j : Fin n}
    (hij : i ≠ j) (hi : d i = 0) (hj : 2 ≤ d j) :
    SkewCover d (skewTransfer d i j) := by
  refine ⟨Equiv.refl _, ?_⟩
  refine ⟨j, i, hij.symm, ?_, ?_, ?_, ?_, ?_⟩
  · simp [skewTransfer, hij]
    omega
  · simp [skewTransfer, hij, hi]
  · simp [skewTransfer]
    omega
  · simp [skewTransfer, hij, hi]
  · intro k hkj hki
    simp [skewTransfer, hki, hkj]

/-- Each transfer decreases the sum of squares, which bounds the number of
iterations in the printed argument. -/
theorem skewSquareEnergy_skewTransfer_lt {n : ℕ} (d : Fin n → ℕ) {i j : Fin n}
    (hij : i ≠ j) (hi : d i = 0) (hj : 2 ≤ d j) :
    skewSquareEnergy (skewTransfer d i j) < skewSquareEnergy d := by
  classical
  let e := skewTransfer d i j
  have hpoint (k : Fin n) :
      (e k : ℤ) ^ 2 + (if k = j then 2 * (d j : ℤ) else 0) =
        (d k : ℤ) ^ 2 + (if k = j then 1 else 0) +
          (if k = i then 1 else 0) := by
    by_cases hki : k = i
    · subst k
      simp [e, hij, hi]
    by_cases hkj : k = j
    · subst k
      simp only [e, skewTransfer_right, hki, ↓reduceIte]
      rw [Nat.cast_sub (show 1 ≤ d j by omega)]
      push_cast
      ring
    simp [e, skewTransfer, hki, hkj]
  have hsum := congrArg (fun f : Fin n → ℤ => ∑ k, f k) (funext hpoint)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hsum
  have hlt : (∑ k, (e k : ℤ) ^ 2) < ∑ k, (d k : ℤ) ^ 2 := by
    have hj' : (1 : ℤ) ≤ d j := by exact_mod_cast (show 1 ≤ d j by omega)
    linarith
  exact_mod_cast hlt


/-- The printed iteration reaches a vector with only zero/one entries away
from the distinguished maximum-degree vertex. -/
theorem exists_hub_terminal {n : ℕ} (_hn : 2 ≤ n) (i₀ : Fin n) (d : Fin n → ℕ)
    (hd : ∑ i, d i = n - 1) (hmax : ∀ i, d i ≤ d i₀) :
    ∃ e : Fin n → ℕ, (∑ i, e i) = n - 1 ∧ e i₀ = d i₀ ∧
      (∀ i, i ≠ i₀ → e i ≤ 1) ∧ (d = e ∨ SkewPrecedes d e) := by
  classical
  induction hE : skewSquareEnergy d using Nat.strong_induction_on generalizing d with
  | h m ih =>
    by_cases hterm : ∀ i, i ≠ i₀ → d i ≤ 1
    · exact ⟨d, hd, rfl, hterm, Or.inl rfl⟩
    push Not at hterm
    obtain ⟨j, hji₀, hj⟩ := hterm
    have hj2 : 2 ≤ d j := by omega
    have hi₀2 : 2 ≤ d i₀ := hj2.trans (hmax j)
    have hzero : ∃ i, i ≠ i₀ ∧ d i = 0 := by
      by_contra h
      push Not at h
      have hone : ∀ i ∈ Finset.univ.erase i₀, 1 ≤ d i := by
        intro i hi
        have hii₀ := Finset.ne_of_mem_erase hi
        exact Nat.one_le_iff_ne_zero.mpr (h i hii₀)
      have hcard := Finset.card_nsmul_le_sum
        (Finset.univ.erase i₀) (fun i => d i) 1 hone
      simp only [nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin] at hcard
      have hsplit : (∑ i ∈ Finset.univ.erase i₀, d i) + d i₀ = n - 1 := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ i₀), hd]
      have hle : (n - 1) + d i₀ ≤ n - 1 := by
        calc
          (n - 1) + d i₀ ≤ (∑ i ∈ Finset.univ.erase i₀, d i) + d i₀ :=
            Nat.add_le_add_right hcard _
          _ = n - 1 := hsplit
      omega
    obtain ⟨i, hii₀, hi⟩ := hzero
    let e := skewTransfer d i j
    have hij : i ≠ j := by
      intro h
      subst j
      omega
    have hsum : ∑ k, e k = n - 1 := by
      have hsumeq := (skewCover_skewTransfer d hij hi hj2).sum_eq
      exact (hd.symm.trans hsumeq).symm
    have hei₀ : e i₀ = d i₀ := by
      simp [e, skewTransfer, hii₀.symm, hji₀.symm]
    have hmaxe : ∀ k, e k ≤ e i₀ := by
      change ∀ k, skewTransfer d i j k ≤ e i₀
      intro k
      by_cases hk₀ : k = i₀
      · subst k
        exact le_rfl
      by_cases hki : k = i
      · subst k
        rw [skewTransfer_left d hij, hei₀, hi]
        omega
      by_cases hkj : k = j
      · subst k
        rw [skewTransfer_right, hei₀]
        have := hmax j
        omega
      rw [skewTransfer_other d hki hkj, hei₀]
      exact hmax k
    have hlt : skewSquareEnergy e < m := by
      rw [← hE]
      exact skewSquareEnergy_skewTransfer_lt d hij hi hj2
    obtain ⟨f, hfsum, hfi₀, hfterm, hchain⟩ :=
      ih (skewSquareEnergy e) hlt e hsum hmaxe rfl
    refine ⟨f, hfsum, hfi₀.trans hei₀, hfterm, ?_⟩
    have hstart : SkewPrecedes d e := Relation.TransGen.single
      (skewCover_skewTransfer d hij hi hj2)
    rcases hchain with hde | hde
    · exact Or.inr (hde ▸ hstart)
    · exact Or.inr (hstart.trans hde)


/-- On a finite set where a degree vector has only zero/one entries, its sum
is the number of entries equal to one. -/
theorem sum_eq_card_filter_eq_one_of_le_one {n : ℕ} {s : Finset (Fin n)}
    (d : Fin n → ℕ) (hd : ∀ i ∈ s, d i ≤ 1) :
    (∑ i ∈ s, d i) = (s.filter fun i => d i = 1).card := by
  classical
  calc
    (∑ i ∈ s, d i) = ∑ i ∈ s, if d i = 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs with h
      · exact h
      · have := hd i hi
        omega
    _ = _ := by simp

/-- A terminal vector is a hub of degree `Δ`, exactly `n - Δ - 1` other
entries equal to one, and exactly `Δ` zero entries. -/
def IsHubDegreeVector {n : ℕ} (d : Fin n → ℕ) (i₀ : Fin n) (Δ : ℕ) : Prop :=
  d i₀ = Δ ∧ (∀ i, i ≠ i₀ → d i ≤ 1) ∧
    ((Finset.univ.erase i₀).filter fun i => d i = 1).card = n - Δ - 1 ∧
    ((Finset.univ.erase i₀).filter fun i => d i = 0).card = Δ

/-- Two terminal degree vectors with the same hub value and the same total
are related by a relabelling. -/
theorem exists_perm_comp_eq_of_hub_terminal {n : ℕ} (d e : Fin n → ℕ)
    (i₀ : Fin n) (hdsum : ∑ i, d i = ∑ i, e i) (hhi : d i₀ = e i₀)
    (hd : ∀ i, i ≠ i₀ → d i ≤ 1) (he : ∀ i, i ≠ i₀ → e i ≤ 1) :
    ∃ σ : Equiv.Perm (Fin n), e ∘ σ = d := by
  classical
  have hoffd : (∑ i ∈ Finset.univ.erase i₀, d i) =
      ((Finset.univ.erase i₀).filter fun i => d i = 1).card :=
    sum_eq_card_filter_eq_one_of_le_one (s := Finset.univ.erase i₀) d
      (fun i hi => hd i (Finset.ne_of_mem_erase hi))
  have hoffe : (∑ i ∈ Finset.univ.erase i₀, e i) =
      ((Finset.univ.erase i₀).filter fun i => e i = 1).card :=
    sum_eq_card_filter_eq_one_of_le_one (s := Finset.univ.erase i₀) e
      (fun i hi => he i (Finset.ne_of_mem_erase hi))
  have hsplitd : (∑ i ∈ Finset.univ.erase i₀, d i) + d i₀ = ∑ i, d i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i₀)
  have hsplitE : (∑ i ∈ Finset.univ.erase i₀, e i) + e i₀ = ∑ i, e i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i₀)
  have hoff : (∑ i ∈ Finset.univ.erase i₀, d i) =
      ∑ i ∈ Finset.univ.erase i₀, e i := by omega
  have hone : ((Finset.univ.erase i₀).filter fun i => d i = 1).card =
      ((Finset.univ.erase i₀).filter fun i => e i = 1).card := by
    omega
  have hzero : ((Finset.univ.erase i₀).filter fun i => d i = 0).card =
      ((Finset.univ.erase i₀).filter fun i => e i = 0).card := by
    have hcd := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.erase i₀) (fun i => d i = 1)
    have hce := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.erase i₀) (fun i => e i = 1)
    have hnotd : (Finset.univ.erase i₀).filter (fun i => ¬d i = 1) =
        (Finset.univ.erase i₀).filter (fun i => d i = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h
        have := hd i h.1
        exact ⟨h.1, by omega⟩
      · intro h
        exact ⟨h.1, by simp [h.2]⟩
    have hnotE : (Finset.univ.erase i₀).filter (fun i => ¬e i = 1) =
        (Finset.univ.erase i₀).filter (fun i => e i = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h
        have := he i h.1
        exact ⟨h.1, by omega⟩
      · intro h
        exact ⟨h.1, by simp [h.2]⟩
    rw [hnotd] at hcd
    rw [hnotE] at hce
    omega
  have hcard (k : ℕ) :
      Fintype.card {i : Fin n // d i = k} = Fintype.card {i : Fin n // e i = k} := by
    simp only [Fintype.card_subtype]
    by_cases hk : 2 ≤ k
    · have hfd : (Finset.univ.filter fun i => d i = k) =
          if d i₀ = k then {i₀} else ∅ := by
        split_ifs with h
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hid
            by_contra hii
            have := hd i hii
            omega
          · intro hik
            subst i
            exact h
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hid
          by_cases hii : i = i₀
          · subst i
            exact h hid
          · have := hd i hii
            omega
      have hfe : (Finset.univ.filter fun i => e i = k) =
          if e i₀ = k then {i₀} else ∅ := by
        split_ifs with h
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hie
            by_contra hii
            have := he i hii
            omega
          · intro hik
            subst i
            exact h
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hie
          by_cases hii : i = i₀
          · subst i
            exact h hie
          · have := he i hii
            omega
      rw [hfd, hfe, ← hhi]
    · have hfilter (f : Fin n → ℕ) (k : ℕ) :
          (Finset.univ.filter fun i => f i = k) =
            if f i₀ = k then insert i₀ ((Finset.univ.erase i₀).filter fun i => f i = k)
            else (Finset.univ.erase i₀).filter (fun i => f i = k) := by
        split_ifs with h
        · ext i
          by_cases hii : i = i₀
          · subst i
            simp [h]
          · simp [hii]
        · ext i
          by_cases hii : i = i₀
          · subst i
            simp [h]
          · simp [hii]
      interval_cases k
      · rw [hfilter, hfilter, ← hhi]
        split_ifs
        · simpa using congrArg Nat.succ hzero
        · exact hzero
      · rw [hfilter, hfilter, ← hhi]
        split_ifs
        · simpa using congrArg Nat.succ hone
        · exact hone
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv
    (fun k => Fintype.equivOfCardEq (hcard k))
  refine ⟨σ, funext (fun i => ?_)⟩
  exact Equiv.ofFiberEquiv_map (fun k => Fintype.equivOfCardEq (hcard k)) i


/-- A hub degree vector with the printed zero/one counts has total degree
`n - 1`, assuming that `Δ ≤ n - 1`. -/
theorem IsHubDegreeVector.sum_eq {n : ℕ} {d : Fin n → ℕ} {i₀ : Fin n} {Δ : ℕ}
    (hΔ : Δ ≤ n - 1) (h : IsHubDegreeVector d i₀ Δ) :
    ∑ i, d i = n - 1 := by
  classical
  obtain ⟨hhi, hle, hone, _hzero⟩ := h
  have hoff : (∑ i ∈ Finset.univ.erase i₀, d i) = n - Δ - 1 := by
    rw [sum_eq_card_filter_eq_one_of_le_one (s := Finset.univ.erase i₀) d
      (fun i hi => hle i (Finset.ne_of_mem_erase hi)), hone]
  have hsplit : (∑ i ∈ Finset.univ.erase i₀, d i) + d i₀ = ∑ i, d i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i₀)
  rw [hoff, hhi] at hsplit
  omega

/-- **Source 1297, skew reduction.** Every degree vector is equal, up to a
relabelling of the printed hub vector, or precedes that relabelling in the
skewness order. The proof is the printed transfer iteration, with termination
measured by `skewSquareEnergy`. -/
theorem eq_or_skewPrecedes_hub {n : ℕ} (hn : 2 ≤ n) (d d' : Fin n → ℕ)
    (i₀ : Fin n) (hd : ∑ i, d i = n - 1) (hmax : ∀ i, d i ≤ d i₀)
    (hd' : IsHubDegreeVector d' i₀ (d i₀)) :
    ∃ σ : Equiv.Perm (Fin n), d' ∘ σ = d ∨ SkewPrecedes d (d' ∘ σ) := by
  classical
  have hΔ : d i₀ ≤ n - 1 := by
    rw [← hd]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ i₀)
  have hd'sum : ∑ i, d' i = n - 1 := IsHubDegreeVector.sum_eq hΔ hd'
  obtain ⟨e, hesum, hei₀, heterm, hchain⟩ := exists_hub_terminal hn i₀ d hd hmax
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_hub_terminal e d' i₀
    (hesum.trans hd'sum.symm) (hei₀.trans hd'.1.symm) heterm hd'.2.1
  refine ⟨σ, ?_⟩
  rcases hchain with hde | hde
  · exact Or.inl (hσ.trans hde.symm)
  · exact Or.inr (hσ ▸ hde)

/-- The height of the original fixed-degree tree is stochastically dominated
by that of the printed hub tree. -/
theorem degreeHeightCDF_hub_le {n : ℕ} (hn : 2 ≤ n) (d d' : Fin n → ℕ)
    (i₀ : Fin n) (hd : ∑ i, d i = n - 1) (hmax : ∀ i, d i ≤ d i₀)
    (hd' : IsHubDegreeVector d' i₀ (d i₀)) (t : ℝ) :
    degreeHeightCDF d' t ≤ degreeHeightCDF d t := by
  obtain ⟨σ, hσ | hσ⟩ := eq_or_skewPrecedes_hub hn d d' i₀ hd hmax hd'
  · rw [← hσ, degreeHeightCDF_relabel]
  · have h := stochastic_order_height (by omega) d (d' ∘ σ) hd hσ t
    rwa [degreeHeightCDF_relabel] at h

end CriticalTrees.Optimality
