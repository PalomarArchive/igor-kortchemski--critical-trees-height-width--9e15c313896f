module

public import CriticalTrees.Cauchy.ScalarLimitLaplace
public import CriticalTrees.Cauchy.ScalarLimitIntegral
public import CriticalTrees.Probability.FloorIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-! # Histogram bounds for the compensated scalar Laplace residual -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- The numerator of the limiting compensated kernel. -/
noncomputable def scalarCompensator (lam x : ℝ) : ℝ :=
  Real.exp (-lam * x) - 1 + if x ≤ 1 then lam * x else 0

theorem scalarCompensator_bound_small {lam x : ℝ} (hlam : 0 ≤ lam)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : |scalarCompensator lam x| ≤ lam ^ 2 * x ^ 2 := by
  obtain rfl | hxp := hx.eq_or_lt
  · simp [scalarCompensator]
  · have hh := cauchyLaplaceKernel_bound_small hlam hxp hx1
    rw [cauchyLaplaceKernel, abs_div, abs_of_nonneg (sq_nonneg x),
      div_le_iff₀ (sq_pos_of_pos hxp)] at hh
    exact hh

theorem scalarCompensator_bound {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    |scalarCompensator lam x| ≤ 1 + lam := by
  have he : Real.exp (-lam * x) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hx)
  unfold scalarCompensator
  split_ifs with hx1
  · rw [abs_le]
    constructor <;> nlinarith [Real.exp_pos (-lam * x)]
  · rw [add_zero, abs_of_nonpos (by linarith)]
    linarith [Real.exp_pos (-lam * x)]

/-- A two-sided Potter envelope for the positive increment histogram, after
discarding finitely many offspring atoms. -/
theorem exists_scalar_histogram_bound (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : ℝ, 0 < x → M ≤ ⌊x * a n⌋₊ + 1 →
        (n : ℝ) * a n * (μ (⌊x * a n⌋₊ + 1)).toReal ≤
          C * (x ^ (-3 / 2 : ℝ) + x ^ (-5 / 2 : ℝ)) := by
  obtain ⟨L, hm, hp, hL, hmass⟩ := hμ.2
  obtain ⟨A, B, hA, hB, hu⟩ := Probability.exists_slowlyVarying_potter_upper hm hp hL
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨D, E, hD, _, hr⟩ := Probability.exists_slowlyVarying_potter_reverse hm hp hL
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let M := max 2 (Nat.ceil (max B E))
  refine ⟨2 * (A + D), by positivity, M, le_max_left _ _, ?_⟩
  have hat := ha.tendsto_atTop hμ
  have hs := ha.mul_witness_div_tendsto_one hμ L hm hp hL hmass
  filter_upwards [hat.eventually_ge_atTop (max B E), hat.eventually hp,
    hs.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with n han hLn hsN
  intro x hx hxM
  let k := ⌊x * a n⌋₊ + 1
  have hak : 0 < a n := hB.trans_le ((le_max_left _ _).trans han)
  have hkM : M ≤ k := hxM
  have hk1 : 1 ≤ k := by dsimp [M] at hkM; omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkB : B ≤ (k : ℝ) := by
    calc
      B ≤ max B E := le_max_left _ _
      _ ≤ (Nat.ceil (max B E) : ℝ) := Nat.le_ceil _
      _ ≤ (k : ℝ) := by exact_mod_cast (le_max_right 2 _ |>.trans hkM)
  have hkE : E ≤ (k : ℝ) := (le_max_right _ _).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _ |>.trans hkM)))
  let r := (k : ℝ) / a n
  have hrpos : 0 < r := div_pos hkpos hak
  have hxr : x ≤ r := by
    apply (le_div_iff₀ hak).2
    dsimp only [k]
    push_cast
    linarith [Nat.lt_floor_add_one (x * a n)]
  have hmassEq : (n : ℝ) * a n * (μ k).toReal =
      ((n : ℝ) * L (a n) / a n) * (L k / L (a n)) * r ^ (-2 : ℝ) := by
    rw [hmass k hk1, Real.rpow_neg hrpos.le, Real.rpow_two]
    dsimp only [r]
    field_simp [hLn.ne', hak.ne', hkpos.ne']
  have hs0 : 0 ≤ (n : ℝ) * L (a n) / a n := by positivity
  have hratio0 : 0 ≤ L k / L (a n) := by
    rw [show L (k : ℝ) = (μ k).toReal * (k : ℝ) ^ 2 by
      have hh := hmass k hk1
      field_simp at hh
      linarith]
    positivity
  change (n : ℝ) * a n * (μ k).toReal ≤ _
  rw [hmassEq]
  have hpow3 : r ^ (-3 / 2 : ℝ) ≤ x ^ (-3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx hxr (by norm_num)
  have hpow5 : r ^ (-5 / 2 : ℝ) ≤ x ^ (-5 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx hxr (by norm_num)
  by_cases har : a n ≤ (k : ℝ)
  · have hratio := hu (a n) k ((le_max_left _ _).trans han) har
    have hh : ((n : ℝ) * L (a n) / a n) * (L k / L (a n)) * r ^ (-2 : ℝ) ≤
        2 * A * r ^ (-3 / 2 : ℝ) := by
      calc
        _ ≤ 2 * (A * r ^ (1 / 2 : ℝ)) * r ^ (-2 : ℝ) := by
          gcongr
        _ = _ := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hrpos]
          norm_num
          ring
    apply hh.trans
    nlinarith [Real.rpow_nonneg hx.le (-3 / 2 : ℝ),
      Real.rpow_nonneg hx.le (-5 / 2 : ℝ),
      mul_le_mul_of_nonneg_left hpow3 (show 0 ≤ 2 * A by positivity)]
  · have hka : (k : ℝ) ≤ a n := le_of_not_ge har
    have hratio := hr k (a n) hkE hka
    have hinv : a n / (k : ℝ) = r⁻¹ := by dsimp [r]; rw [inv_div]
    rw [hinv, Real.inv_rpow hrpos.le, ← Real.rpow_neg hrpos.le] at hratio
    have hratio' : L k / L (a n) ≤ D * r ^ (-1 / 2 : ℝ) := by
      convert hratio using 1
      norm_num
    have hh : ((n : ℝ) * L (a n) / a n) * (L k / L (a n)) * r ^ (-2 : ℝ) ≤
        2 * D * r ^ (-5 / 2 : ℝ) := by
      calc
        _ ≤ 2 * (D * r ^ (-1 / 2 : ℝ)) * r ^ (-2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hsN.le hratio' hratio0 (by norm_num)) (Real.rpow_nonneg hrpos.le _)
        _ = _ := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hrpos]
          norm_num
          ring
    apply hh.trans
    nlinarith [Real.rpow_nonneg hx.le (-3 / 2 : ℝ),
      Real.rpow_nonneg hx.le (-5 / 2 : ℝ),
      mul_le_mul_of_nonneg_left hpow5 (show 0 ≤ 2 * D by positivity)]

end CriticalTrees.Cauchy
