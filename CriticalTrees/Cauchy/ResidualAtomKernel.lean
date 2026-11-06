module

public import CriticalTrees.Cauchy.ResidualSeries
public import CriticalTrees.Law.CriticalRealMean
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

/-! # The actual offspring-atom residual kernel

Finite power deficits identify the critical PGF residual with an integrable
expectation under the actual offspring law. Bounds retain both endpoints.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

/-- Finite residual contribution of an offspring atom. Its zero-th term is zero. -/
def atomResidual (j : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, (1 - (1 - s)^i)

@[simp] theorem atomResidual_zero (s : ℝ) : atomResidual 0 s = 0 := by
  simp [atomResidual]

theorem atomResidual_succ (j : ℕ) (s : ℝ) :
    atomResidual (j + 1) s = atomResidual j s + (1 - (1 - s)^j) := by
  simp only [atomResidual, Finset.sum_range_succ]

theorem atomResidual_nonneg (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    0 ≤ atomResidual j s :=
  Finset.sum_nonneg fun i _ => (Probability.bernoulli_deficit_bounds i hs hsone).1

theorem atomResidual_le_natCast (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    atomResidual j s ≤ (j : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => (Probability.bernoulli_deficit_bounds i hs hsone).2
    _ = _ := by simp

/-- Bernoulli's inequality bounds each finite deficit by its linear part. -/
private theorem deficit_le_linear (i : ℕ) {s : ℝ} (hsone : s ≤ 1) :
    1 - (1 - s)^i ≤ (i : ℝ) * s := by
  have h := one_add_mul_le_pow (a := -s) (by linarith : -2 ≤ -s) i
  have heq : 1 + -s = 1 - s := by ring
  rw [heq] at h
  nlinarith

/-- The atom kernel is bounded by the offspring number times a truncated
linear deficit. -/
theorem atomResidual_le_min (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    atomResidual j s ≤ (j : ℝ) * min 1 (s * (j : ℝ)) := by
  have hterm (i : ℕ) (hi : i ∈ Finset.range j) :
      1 - (1 - s)^i ≤ min 1 (s * (j : ℝ)) := by
    apply le_min (Probability.bernoulli_deficit_bounds i hs hsone).2
    have hij : (i : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
    calc
      _ ≤ (i : ℝ) * s := deficit_le_linear i hsone
      _ ≤ (j : ℝ) * s := mul_le_mul_of_nonneg_right hij hs
      _ = s * (j : ℝ) := mul_comm _ _
  calc
    _ ≤ ∑ _i ∈ Finset.range j, min 1 (s * (j : ℝ)) := Finset.sum_le_sum hterm
    _ = _ := by simp

/-- The finite geometric identity, written without division, includes `s=0`. -/
theorem mul_atomResidual (j : ℕ) (s : ℝ) :
    s * atomResidual j s = s * (j : ℝ) - (1 - (1 - s)^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [atomResidual_succ, pow_succ]
    push_cast
    nlinarith [ih]

theorem atomResidual_eq_sub (j : ℕ) {s : ℝ} (hs : s ≠ 0) :
    atomResidual j s = (j : ℝ) - (1 - (1 - s)^j) / s := by
  have h := mul_atomResidual j s
  field_simp [hs]
  nlinarith [h]

/-- The coarse lower bound is valid through the endpoint `s=1`. -/
theorem atomResidual_ge_sub_inv (j : ℕ) {s : ℝ} (hs : 0 < s) (hsone : s ≤ 1) :
    (j : ℝ) - 1 / s ≤ atomResidual j s := by
  rw [atomResidual_eq_sub j hs.ne']
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right (Probability.bernoulli_deficit_bounds j hs.le hsone).2 hs.le) _

/-- Re-indexing the tail-coefficient prefix adds only its missing zero term. -/
theorem atomResidual_shifted (j : ℕ) (s : ℝ) :
    (∑ k ∈ Finset.range (j - 1), (1 - (1 - s)^(k + 1))) = atomResidual j s := by
  cases j with
  | zero => simp [atomResidual]
  | succ j =>
    simp only [Nat.add_one_sub_one]
    rw [atomResidual, Finset.sum_range_succ']
    simp

/-- Critical first-moment integrability dominates the actual finite kernel. -/
theorem integrable_atomResidual (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    Integrable (fun j : ℕ => atomResidual j s) μ.toMeasure := by
  apply (Law.integrable_natCast_of_critical μ hm).mono'
    (measurable_of_countable (fun j : ℕ => atomResidual j s)).aestronglyMeasurable
  apply Eventually.of_forall
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (atomResidual_nonneg j hs hsone)]
  exact atomResidual_le_natCast j hs hsone

/-- The atom-weighted residual series is genuinely summable. -/
theorem summable_atomResidual (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    Summable (fun j : ℕ => (μ j).toReal * atomResidual j s) := by
  have hfinite : (∑' j : ℕ, (j : ℝ≥0∞) * μ j) ≠ ∞ := by
    rw [show (∑' j : ℕ, (j : ℝ≥0∞) * μ j) = 1 from hm]
    exact ENNReal.one_ne_top
  have hsum : Summable (fun j : ℕ => (j : ℝ) * (μ j).toReal) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.summable_toReal hfinite
  apply Summable.of_nonneg_of_le _ _ hsum
  · intro j
    exact mul_nonneg ENNReal.toReal_nonneg (atomResidual_nonneg j hs hsone)
  · intro j
    calc
      _ ≤ (μ j).toReal * (j : ℝ) :=
        mul_le_mul_of_nonneg_left (atomResidual_le_natCast j hs hsone) ENNReal.toReal_nonneg
      _ = _ := mul_comm _ _

/-- The actual PGF residual equals the summable offspring-atom series. -/
theorem ell_eq_tsum_atomResidual (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    ell μ s = ∑' j : ℕ, (μ j).toReal * atomResidual j s := by
  rw [ell_eq_tail_series μ hm hs hsone,
    weighted_tailCoefficient_sum μ (fun k => 1 - (1 - s)^(k + 1))
      (fun k => (Probability.bernoulli_deficit_bounds (k + 1) hs hsone).1)]
  simp_rw [atomResidual_shifted]

/-- The residual is an actual integrable offspring expectation, with no
integrability or moment estimate added to criticality. -/
theorem ell_eq_integral_atomResidual (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    ell μ s = ∫ j : ℕ, atomResidual j s ∂μ.toMeasure := by
  rw [μ.integral_eq_tsum _ (integrable_atomResidual μ hm hs hsone)]
  simpa only [smul_eq_mul] using ell_eq_tsum_atomResidual μ hm hs hsone

end CriticalTrees.Cauchy
