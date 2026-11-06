module

public import CriticalTrees.Tree.Compression
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-!
# Foata--Fuchs words with a fixed degree vector

This is the source-facing word carrier for `cauchy_revision.tex`, lines
1191--1213. Words have the exact source length `n - 1`; occurrences are counted
with multiplicity. Repeat positions are global repeats in the entire preceding
prefix, rather than duplicates of a moving window. The size-one case is
retained as the unique empty word.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- The degree-sum condition for a rooted tree on `Fin n`. This excludes `n=0`
and retains the valid singleton degree vector when `n=1`. -/
def ValidDegree (d : Fin n → ℕ) : Prop := (∑ i : Fin n, d i) + 1 = n

/-- A degree vector is compressed when its positive entries form the initial
segment. `Compression.positiveCount` is the shared count of that segment. -/
def IsCompressed (d : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, (d i ≠ 0 ↔ i.val < Compression.positiveCount d)

/-- The finite fixed-degree word space from the source. -/
def WordSpace (d : Fin n → ℕ) :=
  {w : Fin (n - 1) → Fin n //
    ∀ i : Fin n, (Finset.univ.filter (fun k : Fin (n - 1) => w k = i)).card = d i}

/-- A position is a repeat exactly when its label appeared anywhere earlier in
the word. -/
def IsRepeat (w : Fin (n - 1) → Fin n) (j : Fin (n - 1)) : Prop :=
  ∃ i : Fin (n - 1), i < j ∧ w i = w j

instance (w : Fin (n - 1) → Fin n) (j : Fin (n - 1)) : Decidable (IsRepeat w j) :=
  inferInstanceAs (Decidable (∃ i : Fin (n - 1), i < j ∧ w i = w j))

/-- Global first occurrence: the position is not a repeat of any earlier word
position. -/
def IsFirstOccurrence (w : Fin (n - 1) → Fin n) (j : Fin (n - 1)) : Prop :=
  ¬ IsRepeat w j

/-- Number of global repeat positions in the whole word. -/
def repeatCount (w : Fin (n - 1) → Fin n) : ℕ :=
  (Finset.univ.filter (IsRepeat w)).card

/-- Number of distinct labels appearing in the word. -/
def supportCount (w : Fin (n - 1) → Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ∃ j : Fin (n - 1), w j = i)).card

private theorem card_filter_eq_fintype_card_subtype {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Fintype.card {x : α // p x} := by
  classical
  rw [← Fintype.card_coe (Finset.univ.filter p)]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl }

private noncomputable def firstOccurrenceEquiv (w : Fin (n - 1) → Fin n) :
    {j : Fin (n - 1) // IsFirstOccurrence w j} ≃
      {i : Fin n // ∃ j : Fin (n - 1), w j = i} :=
  Equiv.ofBijective
    (fun j : {j : Fin (n - 1) // IsFirstOccurrence w j} =>
      (⟨w j.1, ⟨j.1, rfl⟩⟩ : {i : Fin n // ∃ j : Fin (n - 1), w j = i}))
    ⟨by
      intro j k hjk
      apply Subtype.ext
      have hval : w j.1 = w k.1 := congrArg Subtype.val hjk
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hjk' | hkj'
      · exact k.2 ⟨j.1, hjk', hval⟩
      · exact j.2 ⟨k.1, hkj', hval.symm⟩,
     by
      intro i
      obtain ⟨j, hj⟩ := i.2
      let occurrences : Finset (Fin (n - 1)) :=
        Finset.univ.filter (fun k => w k = i.1)
      have hocc : occurrences.Nonempty := ⟨j, by simp [occurrences, hj]⟩
      let j₀ := occurrences.min' hocc
      have hj₀mem : j₀ ∈ occurrences := Finset.min'_mem occurrences hocc
      have hj₀val : w j₀ = i.1 := (Finset.mem_filter.mp hj₀mem).2
      have hj₀first : IsFirstOccurrence w j₀ := by
        intro hrepeat
        obtain ⟨k, hkj, hkv⟩ := hrepeat
        have hkmem : k ∈ occurrences := by
          simp [occurrences, hkv.trans hj₀val]
        have hmin := Finset.min'_le occurrences k hkmem
        omega
      refine ⟨⟨j₀, hj₀first⟩, ?_⟩
      apply Subtype.ext
      exact hj₀val⟩

theorem wordSpace_nonempty {n : ℕ} (d : Fin n → ℕ)
    (hd : ValidDegree d) : Nonempty (WordSpace d) := by
  classical
  let Slot : Type := Σ i : Fin n, Fin (d i)
  have hcard : Fintype.card Slot = n - 1 := by
    simp only [Slot, Fintype.card_sigma, Fintype.card_fin]
    change (∑ i : Fin n, d i) + 1 = n at hd
    omega
  let e : Fin (n - 1) ≃ Slot := (Fintype.equivFinOfCardEq hcard).symm
  let w : Fin (n - 1) → Fin n := fun j => (e j).1
  have hcounts : ∀ i : Fin n,
      (Finset.univ.filter (fun j : Fin (n - 1) => w j = i)).card = d i := by
    intro i
    rw [card_filter_eq_fintype_card_subtype]
    calc
      Fintype.card {j : Fin (n - 1) // w j = i} =
          Fintype.card {s : Slot // s.1 = i} := by
            apply Fintype.card_congr
            refine
              { toFun := fun j => ⟨e j.1, ?_⟩
                invFun := fun s => ⟨e.symm s.1, ?_⟩
                left_inv := ?_
                right_inv := ?_ }
            · exact j.2
            · simpa [w] using s.2
            · intro j
              apply Subtype.ext
              simp
            · intro s
              apply Subtype.ext
              simp
      _ = d i := by
        let fiberEquiv : {s : Slot // s.1 = i} ≃ Fin (d i) := {
          toFun := fun s => by
            cases s with
            | mk s hs =>
              cases s with
              | mk a b =>
                change a = i at hs
                subst a
                exact b
          invFun := fun j => ⟨⟨i, j⟩, rfl⟩
          left_inv := by
            intro s
            apply Subtype.ext
            cases s with
            | mk s hs =>
              cases s with
              | mk a b =>
                change a = i at hs
                subst a
                rfl
          right_inv := by intro j; rfl
        }
        simpa using Fintype.card_congr fiberEquiv
  exact ⟨⟨w, hcounts⟩⟩

theorem wordSpace_supportCount {n : ℕ} (d : Fin n → ℕ)
    (_hd : ValidDegree d) (w : WordSpace d) :
    supportCount w.1 = Compression.positiveCount d := by
  classical
  have hocc (i : Fin n) :
      (∃ j : Fin (n - 1), w.1 j = i) ↔ d i ≠ 0 := by
    rw [← w.2 i]
    constructor
    · rintro ⟨j, hj⟩
      apply ne_of_gt
      apply Finset.card_pos.mpr
      exact ⟨j, by simp [hj]⟩
    · intro hi
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
      exact ⟨j, by simpa using hj⟩
  unfold supportCount Compression.positiveCount
  congr 1
  ext i
  simp [hocc i]

/-- The word subtype stores the exact multiplicity of every label. -/
theorem wordSpace_count {n : ℕ} (d : Fin n → ℕ) (w : WordSpace d)
    (i : Fin n) :
    (Finset.univ.filter (fun j : Fin (n - 1) => w.1 j = i)).card = d i :=
  w.2 i

theorem repeatCount_eq_of_valid {n : ℕ} (d : Fin n → ℕ)
    (hd : ValidDegree d) (w : WordSpace d) :
    repeatCount w.1 = n - Compression.positiveCount d - 1 := by
  classical
  have hfirst :
      Fintype.card {j : Fin (n - 1) // IsFirstOccurrence w.1 j} =
        supportCount w.1 := by
    calc
      Fintype.card {j : Fin (n - 1) // IsFirstOccurrence w.1 j} =
          Fintype.card {i : Fin n // ∃ j : Fin (n - 1), w.1 j = i} :=
            Fintype.card_congr (firstOccurrenceEquiv w.1)
      _ = supportCount w.1 := by
        symm
        exact card_filter_eq_fintype_card_subtype _
  have hfirstCard :
      (Finset.univ.filter (IsFirstOccurrence w.1)).card = supportCount w.1 := by
    calc
      _ = Fintype.card {j : Fin (n - 1) // IsFirstOccurrence w.1 j} :=
        card_filter_eq_fintype_card_subtype _
      _ = supportCount w.1 := hfirst
  have hfirstFilterEq :
      Finset.univ.filter (fun j : Fin (n - 1) => ¬ IsRepeat w.1 j) =
        Finset.univ.filter (IsFirstOccurrence w.1) := by
    ext j
    simp [IsFirstOccurrence]
  have hnotCard :
      (Finset.univ.filter (fun j : Fin (n - 1) => ¬ IsRepeat w.1 j)).card =
        supportCount w.1 := by
    rw [hfirstFilterEq]
    exact hfirstCard
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n - 1)))) (p := IsRepeat w.1)
  have hsplit' : repeatCount w.1 + supportCount w.1 = n - 1 := by
    calc
      repeatCount w.1 + supportCount w.1 =
          (Finset.univ.filter (IsRepeat w.1)).card +
            (Finset.univ.filter (fun j : Fin (n - 1) => ¬ IsRepeat w.1 j)).card := by
              rw [repeatCount, ← hnotCard]
      _ = (Finset.univ : Finset (Fin (n - 1))).card := hsplit
      _ = n - 1 := by simp
  rw [wordSpace_supportCount d hd w] at hsplit'
  omega

end CriticalTrees.FoataFuchs

