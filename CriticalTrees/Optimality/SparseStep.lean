module

public import CriticalTrees.Optimality.SparsePrefixVector
public import CriticalTrees.Optimality.SparseNextSize
public import CriticalTrees.Optimality.LocalDeviation

/-! # A genuine next stage with its uniform local-deviation estimate -/

@[expose] public section

open Filter CriticalTrees.Probability
open scoped BigOperators NNReal Topology

namespace CriticalTrees.Optimality

/-- A stage certificate records a newly selected support point and the actual
ratio estimate for every possible final residual unary mass. -/
structure SparseStepData (P : SparsePrefix) (f : ℕ → ℝ) (B : ℕ) where
  n : ℕ
  n_ge_three : 3 ≤ n
  cutoff_lt : P.cutoff < n
  size_gt : B < sparseCeilSize P.delta n
  budget : P.delta / P.epsilon ≤ (n : ℝ) - 1
  q : ℝ
  q_pos : 0 < q
  q_lt_one : q < 1
  power_small : q ^ (n - 1 : ℕ) < P.delta / (2 * (n : ℝ))
  f_large : 10 / P.delta < f (sparseCeilSize P.delta n)
  ratio : ∀ c : ℝ≥0, (c : ℝ) ≤ P.epsilon →
    0 < integerSumMass (unaryPerturbationLaw P.vector P.vector_zero_pos c)
      (sparseCeilSize P.delta n - 1) (-(n : ℤ)) ∧
    integerSumMass (unaryPerturbationLaw P.vector P.vector_zero_pos c)
        (sparseCeilSize P.delta n) (-1) /
      integerSumMass (unaryPerturbationLaw P.vector P.vector_zero_pos c)
        (sparseCeilSize P.delta n - 1) (-(n : ℤ)) ≤ q ^ (n - 1 : ℕ)

theorem exists_sparse_step (P : SparsePrefix) (f : ℕ → ℝ)
    (hf : Tendsto f atTop atTop) (B : ℕ) : Nonempty (SparseStepData P f B) := by
  obtain ⟨q, hq, hqone, N, hN⟩ := local_deviation_ratio_with_positive_denominator
    P.cutoff P.vector P.vector_zero_pos P.vector_one_pos P.vector_higher_pos
    P.epsilon P.delta P.epsilon_pos P.delta_pos P.vector_mass_eq P.vector_mean_eq
  obtain ⟨n, hn, hmax, hNm, hbudget, hsmall, hf_large⟩ := exists_sparse_next_size f hf
    P.delta_pos P.delta_lt_one P.epsilon_pos hq hqone (max P.cutoff B) N
  have hcut : P.cutoff < n := lt_of_le_of_lt (le_max_left _ _) hmax
  have hB : B < sparseCeilSize P.delta n :=
    (lt_of_le_of_lt (le_max_right _ _) hmax).trans
      (sparseCeil_bounds P.delta_pos P.delta_lt_one (show 0 < n by omega)).1
  refine ⟨{
    n := n
    n_ge_three := hn
    cutoff_lt := hcut
    size_gt := hB
    budget := hbudget
    q := q
    q_pos := hq
    q_lt_one := hqone
    power_small := hsmall
    f_large := hf_large
    ratio := ?_ }⟩
  intro c hc
  let m : ℕ := sparseCeilSize P.delta n
  let s : ℝ := P.delta - (n : ℝ) / (m : ℝ)
  let r : ℝ := P.delta - 1 / (m : ℝ)
  have hparams := sparseCeil_parameters P.delta_pos P.delta_lt_one hn
  change 0 ≤ s ∧ s < P.delta ∧ max s (P.delta / 2) < r ∧ r ≤ P.delta ∧
    -(P.delta - r) * (m : ℝ) = -1 ∧
    -(P.delta - s) * (m : ℝ) = -(n : ℝ) ∧
    (r - s) * (m : ℝ) = (n : ℝ) - 1 at hparams
  obtain ⟨hs, hsδ, hr, hrδ, hk, hl, hgap⟩ := hparams
  have hk' : ((-1 : ℤ) : ℝ) = -(P.delta - r) * (m : ℝ) := by
    simpa only [Int.cast_neg, Int.cast_one] using hk.symm
  have hl' : ((-(n : ℤ) : ℤ) : ℝ) = -(P.delta - s) * (m : ℝ) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using hl.symm
  have hres := hN m hNm c hc s r hs hsδ hr hrδ (-1) (-(n : ℤ)) hk' hl'
  have hncast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have hnat : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    have hreal : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hgapcast : (r - s) * (m : ℝ) = ((n - 1 : ℕ) : ℝ) := hgap.trans hncast.symm
  rw [hgapcast, Real.rpow_natCast] at hres
  exact hres

end CriticalTrees.Optimality
