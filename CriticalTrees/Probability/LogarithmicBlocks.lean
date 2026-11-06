module

public import CriticalTrees.Probability.BernoulliBlocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete logarithmic independent blocks

We take blocks of length `ceil (M*log n)` and use as many disjoint blocks as
fit in `floor (δ*n)` coordinates. If the head probability is at least
`exp (-1/(4*M))`, the expected number of all-head blocks tends to infinity.
Consequently the actual finite iid word has an all-head run of this logarithmic
length with probability tending to one.

The argument gives a concrete lower-run estimate. It does not assert the
source's almost-sure exact longest-run asymptotic or construct its coupling to
dependent good indices.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Probability

noncomputable section

/-- The integer block length that guarantees a run of length at least `M*log n`. -/
def logarithmicBlockLength (M : ℝ) (n : ℕ) : ℕ := Nat.ceil (M * Real.log (n : ℝ))

/-- The number of disjoint logarithmic blocks fitting in the prescribed prefix. -/
def logarithmicBlockCount (M δ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (δ * (n : ℝ)) / logarithmicBlockLength M n

theorem logarithmicBlockLength_ge (M : ℝ) (n : ℕ) :
    M * Real.log (n : ℝ) ≤ (logarithmicBlockLength M n : ℝ) :=
  Nat.le_ceil _

/-- Integer division genuinely places every chosen coordinate in the prefix. -/
theorem logarithmicBlocks_fit (M δ : ℝ) (n : ℕ) :
    logarithmicBlockCount M δ n * logarithmicBlockLength M n ≤
      Nat.floor (δ * (n : ℝ)) :=
  Nat.div_mul_le_self _ _

theorem logarithmicBlockLength_pos {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 2 ≤ n) :
    0 < logarithmicBlockLength M n := by
  have hnreal : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hceil : 1 ≤ logarithmicBlockLength M n :=
    Nat.one_le_ceil_iff.mpr (mul_pos hM (Real.log_pos hnreal))
  omega

/-- A logarithmic block is eventually shorter than `sqrt n`; no rate hypothesis
on the eventual block count is introduced. -/
theorem eventually_logarithmicBlockLength_le_sqrt {M : ℝ} (hM : 0 < M) :
    ∀ᶠ (n : ℕ) in atTop,
      (logarithmicBlockLength M n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (2 * M) by positivity)
  have hlognat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlognat, hsqrt.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with n hlogn hsqrtn hn
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlognonneg := Real.log_nonneg hnreal
  rw [← Real.sqrt_eq_rpow] at hlogn
  have hlogbound : Real.log (n : ℝ) ≤ (1 / (2 * M)) * Real.sqrt (n : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlognonneg,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hlogn
  have hmul := mul_le_mul_of_nonneg_left hlogbound hM.le
  have hcancel : M * (1 / (2 * M)) = (1 / 2 : ℝ) := by
    field_simp [ne_of_gt hM]
  rw [← mul_assoc, hcancel] at hmul
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hM.le hlognonneg)).le
  change (Nat.ceil (M * Real.log (n : ℝ)) : ℝ) ≤ _
  linarith

/-- Rounding the prefix and the block count still leaves at least order
`sqrt n` disjoint blocks. -/
theorem eventually_sqrt_le_logarithmicBlockCount {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) :
    ∀ᶠ (n : ℕ) in atTop,
      (δ / 4) * Real.sqrt (n : ℝ) ≤ (logarithmicBlockCount M δ n : ℝ) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_logarithmicBlockLength_le_sqrt hM,
    hsqrt.eventually_ge_atTop 1, hsqrt.eventually_ge_atTop (4 / δ),
    eventually_ge_atTop 2] with n hlength hsqrtone hsqrtdelta hn
  have hlengthpos := logarithmicBlockLength_pos hM hn
  have hdivnat : Nat.floor (δ * (n : ℝ)) <
      (logarithmicBlockCount M δ n + 1) * logarithmicBlockLength M n := by
    exact (Nat.div_lt_iff_lt_mul hlengthpos).mp (Nat.lt_succ_self _)
  have hdiv : (Nat.floor (δ * (n : ℝ)) : ℝ) <
      ((logarithmicBlockCount M δ n : ℝ) + 1) * (logarithmicBlockLength M n : ℝ) := by
    exact_mod_cast hdivnat
  have hfloor := Nat.lt_floor_add_one (δ * (n : ℝ))
  have hupper := mul_le_mul_of_nonneg_left hlength
    (show (0 : ℝ) ≤ (logarithmicBlockCount M δ n : ℝ) + 1 by positivity)
  have hsqrtnonneg := Real.sqrt_nonneg (n : ℝ)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hdelta : 4 ≤ δ * Real.sqrt (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hsqrtdelta
  have hdelta_n : 4 * Real.sqrt (n : ℝ) ≤ δ * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hdelta hsqrtnonneg
    nlinarith [congrArg (fun x : ℝ => δ * x) hsq]
  have hmain : δ * (n : ℝ) / 2 ≤
      (logarithmicBlockCount M δ n : ℝ) * Real.sqrt (n : ℝ) := by
    nlinarith
  apply (mul_le_mul_iff_right₀ (show 0 < Real.sqrt (n : ℝ) by linarith)).mp
  nlinarith [congrArg (fun x : ℝ => δ * x) hsq]

/-- The explicit lower bound on `q` gives a polynomial lower bound for one
successful block, including the rounding error in the block length. -/
theorem logarithmicBlock_success_lower {M q : ℝ} (hM : 0 < M)
    (hq : Real.exp (-1 / (4 * M)) ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-1 / (4 * M)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      q ^ logarithmicBlockLength M n := by
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hnreal
  have hlognonneg := Real.log_nonneg hnreal
  have hceil : (logarithmicBlockLength M n : ℝ) ≤ M * Real.log (n : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hM.le hlognonneg)).le
  have hnegative : -1 / (4 * M) ≤ (0 : ℝ) := by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hexponent : -1 / (4 * M) - Real.log (n : ℝ) / 4 ≤
      (logarithmicBlockLength M n : ℝ) * (-1 / (4 * M)) := by
    calc
      -1 / (4 * M) - Real.log (n : ℝ) / 4 =
          (M * Real.log (n : ℝ) + 1) * (-1 / (4 * M)) := by
            field_simp [ne_of_gt hM]
            ring
      _ ≤ _ := mul_le_mul_of_nonpos_right hceil hnegative
  calc
    Real.exp (-1 / (4 * M)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) =
        Real.exp (-1 / (4 * M) - Real.log (n : ℝ) / 4) := by
          rw [Real.rpow_def_of_pos hnpos, ← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp ((logarithmicBlockLength M n : ℝ) * (-1 / (4 * M))) :=
      Real.exp_le_exp.mpr hexponent
    _ = Real.exp (-1 / (4 * M)) ^ logarithmicBlockLength M n :=
      Real.exp_nat_mul _ _
    _ ≤ q ^ logarithmicBlockLength M n :=
      pow_le_pow_left₀ (Real.exp_pos _).le hq _

/-- The expected count of successful blocks diverges for the concrete integer
choices, under the explicit head-probability condition. -/
theorem logarithmicBlocks_expected_tendsto_atTop {M δ q : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (hq : Real.exp (-1 / (4 * M)) ≤ q) :
    Tendsto (fun n : ℕ => (logarithmicBlockCount M δ n : ℝ) *
      q ^ logarithmicBlockLength M n) atTop atTop := by
  have hrate : Tendsto (fun n : ℕ =>
      ((δ / 4) * Real.exp (-1 / (4 * M))) * (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
        tendsto_natCast_atTop_atTop)
  apply tendsto_atTop_mono' atTop _ hrate
  filter_upwards [eventually_sqrt_le_logarithmicBlockCount hM hδ,
    eventually_ge_atTop 1] with n hcount hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsuccess := logarithmicBlock_success_lower hM hq hn
  calc
    ((δ / 4) * Real.exp (-1 / (4 * M))) * (n : ℝ) ^ (1 / 4 : ℝ) =
        ((δ / 4) * Real.sqrt (n : ℝ)) *
          (Real.exp (-1 / (4 * M)) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
            rw [Real.sqrt_eq_rpow]
            have hpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) =
                (n : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hnreal]
              norm_num
            calc
              _ = ((δ / 4) * Real.exp (-1 / (4 * M))) *
                  ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [hpow]
              _ = _ := by ring
    _ ≤ (logarithmicBlockCount M δ n : ℝ) *
        (Real.exp (-1 / (4 * M)) * (n : ℝ) ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsuccess (Nat.cast_nonneg _)

/-- Specialization to the actual Bool product: a run of at least `M*log n`
occurs in the disjoint-block word with probability tending to one. -/
theorem logarithmicBlocks_noHeadRun_tendsto_zero (μ : PMF Bool) {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ)
    (hq : Real.exp (-1 / (4 * M)) ≤ (μ true).toReal) :
    Tendsto (fun n : ℕ =>
      (boolBlocksLaw μ (logarithmicBlockCount M δ n) (logarithmicBlockLength M n)
        {ω | ¬HasHeadRun (logarithmicBlockLength M n) (flattenBlocks ω)}).toReal)
      atTop (𝓝 0) :=
  noHeadRun_tendsto_zero μ (logarithmicBlockCount M δ) (logarithmicBlockLength M)
    (logarithmicBlocks_expected_tendsto_atTop hM hδ hq)

end
end CriticalTrees.Probability
