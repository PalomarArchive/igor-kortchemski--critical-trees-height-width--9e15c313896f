module

public import CriticalTrees.Optimality.SparsePrefix
public import CriticalTrees.Optimality.SparseMassLimits
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Infinite sparse supports from the finite-stage recursion -/

@[expose] public section

open Filter
open scoped BigOperators NNReal ENNReal Topology

namespace CriticalTrees.Optimality

structure SparseChain where
  stage : ℕ → SparsePrefix
  initial : stage 0 = SparsePrefix.initial
  growth : ∀ k, (stage k).cutoff < (stage (k + 1)).cutoff
  budget : ∀ k, (stage k).delta / (stage k).epsilon ≤
    ((stage (k + 1)).cutoff : ℝ) - 1
  step : ∀ k, stage (k + 1) =
    (stage k).extend (stage (k + 1)).cutoff (growth k) (budget k)

namespace SparseChain

noncomputable def stagesOfSelector
    (next : ∀ P : SparsePrefix, {n : ℕ // P.cutoff < n ∧
      P.delta / P.epsilon ≤ (n : ℝ) - 1}) : ℕ → SparsePrefix
  | 0 => SparsePrefix.initial
  | k + 1 =>
    let P := stagesOfSelector next k
    P.extend (next P).val (next P).property.1 (next P).property.2

noncomputable def ofSelector
    (next : ∀ P : SparsePrefix, {n : ℕ // P.cutoff < n ∧
      P.delta / P.epsilon ≤ (n : ℝ) - 1}) : SparseChain where
  stage := stagesOfSelector next
  initial := rfl
  growth := fun k => (next (stagesOfSelector next k)).property.1
  budget := fun k => (next (stagesOfSelector next k)).property.2
  step := fun _ => rfl

def support (C : SparseChain) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k + 3 => (C.stage (k + 1)).cutoff

noncomputable def mass (C : SparseChain) : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 8
  | 2 => 1 / 8
  | k + 3 => ((C.stage k).nextMass (C.stage (k + 1)).cutoff
      (C.stage (k + 1)).cutoff_ge_two : ℝ)

theorem mass_nonneg (C : SparseChain) (i : ℕ) : 0 ≤ C.mass i := by
  rcases i with _ | _ | _ | k
  · norm_num [mass]
  · norm_num [mass]
  · norm_num [mass]
  · exact NNReal.coe_nonneg _

theorem support_strictMono (C : SparseChain) : StrictMono C.support := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases i with _ | _ | _ | k
  · norm_num [support]
  · norm_num [support]
  · simpa [support, C.initial, SparsePrefix.initial] using C.growth 0
  · exact C.growth (k + 1)

theorem mass_sum (C : SparseChain) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 3), C.mass i = sparseMass (C.stage k).weights := by
  induction k with
  | zero => norm_num [mass, C.initial, SparsePrefix.initial, sparseMass_add,
      Finset.sum_range_succ]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Finset.sum_range_succ, ih]
    conv_rhs => rw [C.step k]
    simp [SparsePrefix.extend, sparseMass_add, mass]

theorem moment_sum (C : SparseChain) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 3), (C.support i : ℝ) * C.mass i =
      sparseMoment (C.stage k).weights := by
  induction k with
  | zero => norm_num [support, mass, C.initial, SparsePrefix.initial,
      sparseMoment_add, Finset.sum_range_succ]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Finset.sum_range_succ, ih]
    conv_rhs => rw [C.step k]
    simp [SparsePrefix.extend, sparseMoment_add, mass, support]

theorem mass_sum_le_one (C : SparseChain) (k : ℕ) :
    ∑ i ∈ Finset.range k, C.mass i ≤ 1 := by
  rcases k with _ | _ | _ | k
  · norm_num
  · norm_num [mass, Finset.sum_range_succ]
  · norm_num [mass, Finset.sum_range_succ]
  · rw [C.mass_sum]
    exact (C.stage k).mass_lt.le

theorem moment_sum_le_mass (C : SparseChain) (k : ℕ) :
    ∑ i ∈ Finset.range k, (C.support i : ℝ) * C.mass i ≤
      ∑ i ∈ Finset.range k, C.mass i := by
  rcases k with _ | _ | _ | k
  · norm_num
  · norm_num [support, mass, Finset.sum_range_succ]
  · norm_num [support, mass, Finset.sum_range_succ]
  · rw [C.mass_sum, C.moment_sum]
    exact (C.stage k).moment_lt_mass.le

theorem delta_eq (C : SparseChain) (k : ℕ) :
    (C.stage k).delta = (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp [C.initial]
  | succ k ih =>
    rw [C.step k, SparsePrefix.extend_delta, ih, pow_succ]
    ring

theorem tendsto_delta (C : SparseChain) :
    Tendsto (fun k => (C.stage k).delta) atTop (𝓝 0) := by
  simp_rw [C.delta_eq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (3 / 8 : ℝ)

theorem tendsto_mass_deficit (C : SparseChain) :
    Tendsto (fun k => (∑ i ∈ Finset.range k, C.mass i) -
      ∑ i ∈ Finset.range k, (C.support i : ℝ) * C.mass i) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 3).mp
  simpa only [C.mass_sum, C.moment_sum, SparsePrefix.delta] using C.tendsto_delta

theorem mass_moment_limits (C : SparseChain) :
    (∑' i, (C.support i : ℝ≥0∞) * ENNReal.ofReal (C.mass i)) =
      (∑' i, ENNReal.ofReal (C.mass i)) ∧
      (∑' i, ENNReal.ofReal (C.mass i)) ≤ 1 :=
  sparse_mass_limits_ennreal C.support C.mass C.mass_nonneg C.mass_sum_le_one
    C.moment_sum_le_mass C.tendsto_mass_deficit

end SparseChain
end CriticalTrees.Optimality
