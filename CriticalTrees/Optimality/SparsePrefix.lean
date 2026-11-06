module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Tactic

/-! # Finite prefixes for the sparse critical-law construction

The positive deficit is total mass minus first moment. Adding an atom with
mass `δ / (2 * (n - 1))` halves that deficit while preserving unused mass.
-/

@[expose] public section

open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

noncomputable def sparseMass (w : ℕ →₀ ℝ≥0) : ℝ := w.sum fun _ a => (a : ℝ)

noncomputable def sparseMoment (w : ℕ →₀ ℝ≥0) : ℝ :=
  w.sum fun k a => (k : ℝ) * (a : ℝ)

theorem sparseMoment_nonneg (w : ℕ →₀ ℝ≥0) : 0 ≤ sparseMoment w := by
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)

theorem sparseMass_add (w v : ℕ →₀ ℝ≥0) :
    sparseMass (w + v) = sparseMass w + sparseMass v := by
  exact Finsupp.sum_add_index' (by simp) (by intros; simp)

theorem sparseMoment_add (w v : ℕ →₀ ℝ≥0) :
    sparseMoment (w + v) = sparseMoment w + sparseMoment v := by
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [mul_add])

@[simp] theorem sparseMass_single (n : ℕ) (p : ℝ≥0) :
    sparseMass (Finsupp.single n p) = (p : ℝ) := by
  exact Finsupp.sum_single_index (by simp)

@[simp] theorem sparseMoment_single (n : ℕ) (p : ℝ≥0) :
    sparseMoment (Finsupp.single n p) = (n : ℝ) * p := by
  exact Finsupp.sum_single_index (by simp)

structure SparsePrefix where
  cutoff : ℕ
  weights : ℕ →₀ ℝ≥0
  cutoff_ge_two : 2 ≤ cutoff
  support_le : ∀ k, weights k ≠ 0 → k ≤ cutoff
  leaf : weights 0 = 1 / 2
  unary : weights 1 = 1 / 8
  binary : weights 2 = 1 / 8
  mass_lt : sparseMass weights < 1
  moment_lt_mass : sparseMoment weights < sparseMass weights

namespace SparsePrefix

noncomputable def epsilon (P : SparsePrefix) : ℝ := 1 - sparseMass P.weights
noncomputable def delta (P : SparsePrefix) : ℝ :=
  sparseMass P.weights - sparseMoment P.weights

theorem epsilon_pos (P : SparsePrefix) : 0 < P.epsilon := sub_pos.mpr P.mass_lt
theorem delta_pos (P : SparsePrefix) : 0 < P.delta := sub_pos.mpr P.moment_lt_mass

theorem delta_lt_one (P : SparsePrefix) : P.delta < 1 := by
  have h := sparseMoment_nonneg P.weights
  dsimp [delta]
  linarith [P.mass_lt]

noncomputable def initial : SparsePrefix where
  cutoff := 2
  weights := Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 8) +
    Finsupp.single 2 (1 / 8)
  cutoff_ge_two := le_rfl
  support_le := by
    intro k hk
    by_contra h
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk2 : k ≠ 2 := by omega
    simp [hk0, hk1, hk2] at hk
  leaf := by norm_num [Finsupp.single_apply]
  unary := by norm_num [Finsupp.single_apply]
  binary := by norm_num [Finsupp.single_apply]
  mass_lt := by norm_num [sparseMass_add]
  moment_lt_mass := by norm_num [sparseMass_add, sparseMoment_add]

@[simp] theorem initial_epsilon : initial.epsilon = 1 / 4 := by
  norm_num [epsilon, initial, sparseMass_add]

@[simp] theorem initial_delta : initial.delta = 3 / 8 := by
  norm_num [delta, initial, sparseMass_add, sparseMoment_add]

noncomputable def nextMass (P : SparsePrefix) (n : ℕ) (hn : 2 ≤ n) : ℝ≥0 :=
  ⟨P.delta / (2 * ((n : ℝ) - 1)), by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg P.delta_pos.le (by linarith)⟩

theorem nextMass_pos (P : SparsePrefix) (n : ℕ) (hn : 2 ≤ n) :
    0 < P.nextMass n hn := by
  change 0 < P.delta / (2 * ((n : ℝ) - 1))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos P.delta_pos (by linarith)

theorem nextMass_le_half (P : SparsePrefix) (n : ℕ) (hn : 2 ≤ n)
    (hlarge : P.delta / P.epsilon ≤ (n : ℝ) - 1) :
    (P.nextMass n hn : ℝ) ≤ P.epsilon / 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := (div_le_iff₀ P.epsilon_pos).mp hlarge
  change P.delta / (2 * ((n : ℝ) - 1)) ≤ P.epsilon / 2
  apply (div_le_iff₀ (by linarith : 0 < 2 * ((n : ℝ) - 1))).mpr
  nlinarith only [h]

theorem nextMass_deficit (P : SparsePrefix) (n : ℕ) (hn : 2 ≤ n) :
    P.delta - ((n : ℝ) - 1) * (P.nextMass n hn : ℝ) = P.delta / 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  change P.delta - ((n : ℝ) - 1) * (P.delta / (2 * ((n : ℝ) - 1))) = _
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

noncomputable def extend (P : SparsePrefix) (n : ℕ) (hn : P.cutoff < n)
    (hlarge : P.delta / P.epsilon ≤ (n : ℝ) - 1) : SparsePrefix where
  cutoff := n
  weights := P.weights + Finsupp.single n (P.nextMass n (by have := P.cutoff_ge_two; omega))
  cutoff_ge_two := by have := P.cutoff_ge_two; omega
  support_le := by
    intro k hk
    by_contra h
    have hkOld : P.weights k = 0 := by
      by_contra hne
      have := P.support_le k hne
      omega
    have hkn : k ≠ n := by omega
    simp [hkOld, hkn] at hk
  leaf := by
    have hn0 : n ≠ 0 := by have := P.cutoff_ge_two; omega
    simp [P.leaf, hn0.symm]
  unary := by
    have hn1 : n ≠ 1 := by have := P.cutoff_ge_two; omega
    simp [P.unary, hn1.symm]
  binary := by
    have hn2 : n ≠ 2 := by have := P.cutoff_ge_two; omega
    simp [P.binary, hn2.symm]
  mass_lt := by
    rw [sparseMass_add, sparseMass_single]
    have h := P.nextMass_le_half n (by have := P.cutoff_ge_two; omega) hlarge
    have hp := P.epsilon_pos
    dsimp [epsilon] at h hp
    linarith
  moment_lt_mass := by
    rw [sparseMass_add, sparseMass_single, sparseMoment_add, sparseMoment_single]
    have h := P.nextMass_deficit n (by have := P.cutoff_ge_two; omega)
    have hp := P.delta_pos
    dsimp [delta] at h hp
    nlinarith only [h, hp]

theorem extend_delta (P : SparsePrefix) (n : ℕ) (hn : P.cutoff < n)
    (hlarge : P.delta / P.epsilon ≤ (n : ℝ) - 1) :
    (P.extend n hn hlarge).delta = P.delta / 2 := by
  have h := P.nextMass_deficit n (by have := P.cutoff_ge_two; omega)
  dsimp [delta, extend]
  rw [sparseMass_add, sparseMoment_add, sparseMass_single, sparseMoment_single]
  dsimp [delta] at h
  nlinarith only [h]

theorem extend_weights_old (P : SparsePrefix) (n : ℕ) (hn : P.cutoff < n)
    (hlarge : P.delta / P.epsilon ≤ (n : ℝ) - 1) (k : ℕ) (hk : k ≤ P.cutoff) :
    (P.extend n hn hlarge).weights k = P.weights k := by
  have hkn : k ≠ n := by omega
  simp [extend, hkn]

theorem extend_weights_new (P : SparsePrefix) (n : ℕ) (hn : P.cutoff < n)
    (hlarge : P.delta / P.epsilon ≤ (n : ℝ) - 1) :
    (P.extend n hn hlarge).weights n = P.nextMass n (by have := P.cutoff_ge_two; omega) := by
  have hold : P.weights n = 0 := by
    by_contra h
    exact (not_le_of_gt hn) (P.support_le n h)
  simp [extend, hold]

end SparsePrefix
end CriticalTrees.Optimality
