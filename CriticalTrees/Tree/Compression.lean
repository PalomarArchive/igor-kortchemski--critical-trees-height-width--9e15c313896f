module

public import CriticalTrees.Tree.Labeled
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stable compression of labelled degrees

The permutation sends old positive-degree labels, in their original order, to
the initial segment; it then sends old zero-degree labels, also in their
original order, to the final segment. It is constructed from the actual two
filters of `List.finRange`, and is uniquely characterized by that enumeration.

This implements the compression paragraph in `cauchy_revision.tex`, lines
1183–1190. The singleton has zero nonleaf labels; the source's positive lower
bound on their number is valid for sizes at least two.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Compression

variable {n : ℕ}

def positiveCount (d : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i => d i ≠ 0)).card

def positiveLabels (d : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (d i ≠ 0))

def zeroLabels (d : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (d i = 0))

def stableLabels (d : Fin n → ℕ) : List (Fin n) :=
  positiveLabels d ++ zeroLabels d

/-- The inverse permutation enumerates precisely the stable partition. -/
def IsStableCompression (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  List.ofFn σ.symm = stableLabels d

def transportedDegrees (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  fun j => d (σ.symm j)

@[simp] theorem mem_positiveLabels (d : Fin n → ℕ) (i : Fin n) :
    i ∈ positiveLabels d ↔ d i ≠ 0 := by
  simp [positiveLabels]

@[simp] theorem mem_zeroLabels (d : Fin n → ℕ) (i : Fin n) :
    i ∈ zeroLabels d ↔ d i = 0 := by
  simp [zeroLabels]

@[simp] theorem mem_stableLabels (d : Fin n → ℕ) (i : Fin n) :
    i ∈ stableLabels d := by
  by_cases hi : d i = 0 <;> simp [stableLabels, hi]

theorem nodup_positiveLabels (d : Fin n → ℕ) : (positiveLabels d).Nodup :=
  (List.nodup_finRange n).filter _

theorem nodup_zeroLabels (d : Fin n → ℕ) : (zeroLabels d).Nodup :=
  (List.nodup_finRange n).filter _

theorem nodup_stableLabels (d : Fin n → ℕ) : (stableLabels d).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nodup_positiveLabels d, nodup_zeroLabels d, ?_⟩
  intro i hi j hj hij
  subst j
  exact (mem_positiveLabels d i).mp hi ((mem_zeroLabels d i).mp hj)

@[simp] theorem length_positiveLabels (d : Fin n → ℕ) :
    (positiveLabels d).length = positiveCount d := by
  have hset : (positiveLabels d).toFinset = Finset.univ.filter (fun i => d i ≠ 0) := by
    ext i
    simp
  rw [← List.toFinset_card_of_nodup (nodup_positiveLabels d), hset]
  rfl

@[simp] theorem length_stableLabels (d : Fin n → ℕ) : (stableLabels d).length = n := by
  have hset : (stableLabels d).toFinset = Finset.univ := by
    ext i
    simp
  rw [← List.toFinset_card_of_nodup (nodup_stableLabels d), hset]
  simp

theorem sorted_positiveLabels (d : Fin n → ℕ) : (positiveLabels d).SortedLT :=
  ((List.sortedLT_finRange n).pairwise.filter _).sortedLT

theorem sorted_zeroLabels (d : Fin n → ℕ) : (zeroLabels d).SortedLT :=
  ((List.sortedLT_finRange n).pairwise.filter _).sortedLT

def finLengthEquiv {k : ℕ} (h : k = n) : Fin n ≃ Fin k where
  toFun i := ⟨i.val, by simpa only [h] using i.isLt⟩
  invFun i := ⟨i.val, by simpa only [h] using i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical old-to-new permutation, obtained from the exact stable list. -/
def permutation (d : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  ((finLengthEquiv (length_stableLabels d)).trans
    (List.Nodup.getEquivOfForallMemList (stableLabels d)
      (nodup_stableLabels d) (mem_stableLabels d))).symm

theorem permutation_symm_apply (d : Fin n → ℕ) (j : Fin n) :
    (permutation d).symm j = (stableLabels d)[j.val]'(by
      simpa only [length_stableLabels] using j.isLt) := rfl

theorem permutation_isStableCompression (d : Fin n → ℕ) :
    IsStableCompression d (permutation d) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_ofFn, permutation_symm_apply]

theorem eq_permutation_of_isStableCompression (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (hσ : IsStableCompression d σ) : σ = permutation d := by
  have hf : (σ.symm : Fin n → Fin n) = (permutation d).symm :=
    List.ofFn_injective (hσ.trans (permutation_isStableCompression d).symm)
  have he : σ.symm = (permutation d).symm := Equiv.ext (congrFun hf)
  simpa only [Equiv.symm_symm] using congrArg (fun e : Equiv.Perm (Fin n) => e.symm) he

theorem existsUnique_stableCompression (d : Fin n → ℕ) :
    ∃! σ : Equiv.Perm (Fin n), IsStableCompression d σ :=
  ⟨permutation d, permutation_isStableCompression d,
    fun σ hσ => eq_permutation_of_isStableCompression d σ hσ⟩

private theorem permutation_symm_positive_get (d : Fin n → ℕ) (j : Fin n)
    (hj : j.val < positiveCount d) :
    (permutation d).symm j = (positiveLabels d)[j.val]'(by
      simpa only [length_positiveLabels] using hj) := by
  rw [permutation_symm_apply]
  exact List.getElem_append_left (by simpa only [length_positiveLabels] using hj)

private theorem permutation_symm_zero_get (d : Fin n → ℕ) (j : Fin n)
    (hj : positiveCount d ≤ j.val) :
    (permutation d).symm j = (zeroLabels d)[j.val - positiveCount d]'(by
      have hlen := length_stableLabels d
      simp only [stableLabels, List.length_append, length_positiveLabels] at hlen
      have _hjn := j.isLt
      omega) := by
  rw [permutation_symm_apply]
  have hle : (positiveLabels d).length ≤ j.val := by
    simpa only [length_positiveLabels] using hj
  simpa only [stableLabels, length_positiveLabels] using
    (List.getElem_append_right (as := positiveLabels d) (bs := zeroLabels d)
      (h₂ := by
        change j.val < (stableLabels d).length
        rw [length_stableLabels]
        exact j.isLt) hle)

theorem permutation_symm_positive_iff (d : Fin n → ℕ) (j : Fin n) :
    d ((permutation d).symm j) ≠ 0 ↔ j.val < positiveCount d := by
  by_cases hj : j.val < positiveCount d
  · have hpos : d ((permutation d).symm j) ≠ 0 := by
      rw [permutation_symm_positive_get d j hj]
      exact (mem_positiveLabels d _).mp (List.getElem_mem _)
    exact iff_of_true hpos hj
  · have hzero : d ((permutation d).symm j) = 0 := by
      rw [permutation_symm_zero_get d j (Nat.le_of_not_gt hj)]
      exact (mem_zeroLabels d _).mp (List.getElem_mem _)
    exact iff_of_false (fun h => h hzero) hj

theorem permutation_positive_iff (d : Fin n → ℕ) (i : Fin n) :
    d i ≠ 0 ↔ ((permutation d) i).val < positiveCount d := by
  simpa only [Equiv.symm_apply_apply] using
    permutation_symm_positive_iff d ((permutation d) i)

theorem permutation_zero_iff (d : Fin n → ℕ) (i : Fin n) :
    d i = 0 ↔ positiveCount d ≤ ((permutation d) i).val := by
  simpa only [not_not, not_lt] using not_congr (permutation_positive_iff d i)

theorem permutation_positive_order (d : Fin n → ℕ) (i j : Fin n)
    (hi : d i ≠ 0) (hj : d j ≠ 0) :
    (permutation d) i < (permutation d) j ↔ i < j := by
  have ha := (permutation_positive_iff d i).mp hi
  have hb := (permutation_positive_iff d j).mp hj
  have h : (positiveLabels d)[((permutation d) i).val]'(by simpa using ha) <
        (positiveLabels d)[((permutation d) j).val]'(by simpa using hb) ↔
      ((permutation d) i).val < ((permutation d) j).val :=
    (sorted_positiveLabels d).getElem_lt_getElem_iff
  rw [← permutation_symm_positive_get d _ ha, ← permutation_symm_positive_get d _ hb,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact h.symm

theorem permutation_zero_order (d : Fin n → ℕ) (i j : Fin n)
    (hi : d i = 0) (hj : d j = 0) :
    (permutation d) i < (permutation d) j ↔ i < j := by
  have ha := (permutation_zero_iff d i).mp hi
  have hb := (permutation_zero_iff d j).mp hj
  have hia : ((permutation d) i).val - positiveCount d < (zeroLabels d).length := by
    have hlen := length_stableLabels d
    simp only [stableLabels, List.length_append, length_positiveLabels] at hlen
    have hn := ((permutation d) i).isLt
    omega
  have hib : ((permutation d) j).val - positiveCount d < (zeroLabels d).length := by
    have hlen := length_stableLabels d
    simp only [stableLabels, List.length_append, length_positiveLabels] at hlen
    have hn := ((permutation d) j).isLt
    omega
  have h : (zeroLabels d)[((permutation d) i).val - positiveCount d]'hia <
        (zeroLabels d)[((permutation d) j).val - positiveCount d]'hib ↔
      ((permutation d) i).val - positiveCount d <
        ((permutation d) j).val - positiveCount d :=
    (sorted_zeroLabels d).getElem_lt_getElem_iff
  rw [← permutation_symm_zero_get d _ ha, ← permutation_symm_zero_get d _ hb,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  constructor
  · intro hij
    apply h.mpr
    change ((permutation d) i).val < ((permutation d) j).val at hij
    omega
  · intro hij
    have hh := h.mp hij
    change ((permutation d) i).val < ((permutation d) j).val
    omega

/-- All reviewed range and relative-order claims for any permutation satisfying
the exact stable enumeration. -/
theorem isStableCompression_ranges_and_order (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (hσ : IsStableCompression d σ) :
    (∀ i, d i ≠ 0 ↔ (σ i).val < positiveCount d) ∧
    (∀ i, d i = 0 ↔ positiveCount d ≤ (σ i).val) ∧
    (∀ i j, d i ≠ 0 → d j ≠ 0 → (σ i < σ j ↔ i < j)) ∧
    (∀ i j, d i = 0 → d j = 0 → (σ i < σ j ↔ i < j)) := by
  rw [eq_permutation_of_isStableCompression d σ hσ]
  exact ⟨permutation_positive_iff d, permutation_zero_iff d,
    permutation_positive_order d, permutation_zero_order d⟩

theorem sum_transportedDegrees (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (∑ j : Fin n, transportedDegrees d σ j) = ∑ i : Fin n, d i :=
  σ.symm.bijective.sum_comp d

theorem transportedDegrees_compressed (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (hσ : IsStableCompression d σ) :
    (∀ j, transportedDegrees d σ j ≠ 0 ↔ j.val < positiveCount d) ∧
    (∀ j, transportedDegrees d σ j = 0 ↔ positiveCount d ≤ j.val) := by
  rw [eq_permutation_of_isStableCompression d σ hσ]
  constructor
  · exact permutation_symm_positive_iff d
  · intro j
    simpa only [transportedDegrees, not_not, not_lt] using
      not_congr (permutation_symm_positive_iff d j)

theorem transportedDegrees_sum_add_one (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (hd : (∑ i : Fin n, d i) + 1 = n) :
    (∑ j : Fin n, transportedDegrees d σ j) + 1 = n := by
  rw [sum_transportedDegrees]
  exact hd

theorem positiveCount_le_sum (d : Fin n → ℕ) : positiveCount d ≤ ∑ i : Fin n, d i := by
  calc
    positiveCount d = ∑ _i ∈ Finset.univ.filter (fun i => d i ≠ 0), 1 := by
      simp [positiveCount]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => d i ≠ 0), d i := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2
    _ = ∑ i : Fin n, d i := Finset.sum_filter_ne_zero _

theorem positiveCount_eq_zero_iff (d : Fin n → ℕ) :
    positiveCount d = 0 ↔ ∀ i, d i = 0 := by
  simp [positiveCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- The degree constraint entails the exact singleton exception and the
source's nontrivial-size bounds. -/
theorem positiveCount_bounds (d : Fin n → ℕ) (hd : (∑ i : Fin n, d i) + 1 = n) :
    1 ≤ n ∧ positiveCount d ≤ n - 1 ∧
      (positiveCount d = 0 ↔ n = 1) ∧
      (2 ≤ n → 1 ≤ positiveCount d ∧ positiveCount d ≤ n - 1) := by
  have hle := positiveCount_le_sum d
  have hzero : positiveCount d = 0 ↔ n = 1 := by
    constructor
    · intro hm
      have hall := (positiveCount_eq_zero_iff d).mp hm
      have hs : (∑ i : Fin n, d i) = 0 := by simp only [hall, Finset.sum_const_zero]
      omega
    · intro hn
      apply (positiveCount_eq_zero_iff d).mpr
      intro i
      have hi := Finset.single_le_sum (f := d)
        (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
      omega
  refine ⟨by omega, by omega, hzero, ?_⟩
  intro hn
  have hm : positiveCount d ≠ 0 := fun hh => by have := hzero.mp hh; omega
  omega

theorem singleton_compression (d : Fin 1 → ℕ) (hd : (∑ i : Fin 1, d i) + 1 = 1) :
    positiveCount d = 0 ∧ (∀ i, d i = 0) ∧
      IsStableCompression d (Equiv.refl (Fin 1)) := by
  have hm := (positiveCount_bounds d hd).2.2.1.mpr rfl
  have hall := (positiveCount_eq_zero_iff d).mp hm
  refine ⟨hm, hall, ?_⟩
  simp [IsStableCompression, stableLabels, positiveLabels, zeroLabels, hall,
    List.finRange_succ]

/-- Source fixed-degree labelled tree space. -/
abbrev DegreeFiber (d : Fin n → ℕ) := {T : LabeledTree n // T.degree = d}

theorem degree_relabel_eq_transported (T : LabeledTree n) (σ : Equiv.Perm (Fin n))
    (d : Fin n → ℕ) (hT : T.degree = d) :
    (T.relabel σ).degree = transportedDegrees d σ := by
  funext j
  simpa only [Equiv.apply_symm_apply, transportedDegrees, hT] using
    T.degree_relabel σ (σ.symm j)

@[simp] theorem transportedDegrees_symm (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    transportedDegrees (transportedDegrees d σ) σ.symm = d := by
  funext i
  simp only [transportedDegrees, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Restrict the existing concrete parent-conjugating relabelling equivalence
to its exact source and target degree fibres. -/
def degreeFiberRelabelEquiv (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    DegreeFiber d ≃ DegreeFiber (transportedDegrees d σ) where
  toFun T := ⟨T.val.relabel σ, degree_relabel_eq_transported T.val σ d T.property⟩
  invFun T := ⟨T.val.relabel σ.symm, by
    simpa only [transportedDegrees_symm] using
      degree_relabel_eq_transported T.val σ.symm (transportedDegrees d σ) T.property⟩
  left_inv T := Subtype.ext (T.val.relabel_symm_relabel σ)
  right_inv T := by
    apply Subtype.ext
    simpa only [Equiv.symm_symm] using T.val.relabel_symm_relabel σ.symm

@[simp] theorem degreeFiberRelabelEquiv_apply (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (T : DegreeFiber d) :
    (degreeFiberRelabelEquiv d σ T).val = T.val.relabel σ := rfl

@[simp] theorem degreeFiberRelabelEquiv_height (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (T : DegreeFiber d) :
    (degreeFiberRelabelEquiv d σ T).val.height = T.val.height :=
  T.val.height_relabel σ

end CriticalTrees.Compression
