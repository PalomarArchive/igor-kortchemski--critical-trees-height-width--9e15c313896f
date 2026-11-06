module

public import CriticalTrees.Cauchy.LocalBridgeRegularity
import Mathlib.Tactic

/-! # A uniform bound for all large increment masses -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Potter domination for the local masses, allowing either order of the atoms. -/
theorem local_mass_ratio_le (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ j k : ℕ, B ≤ j → B ≤ k →
      (μ k).toReal / (μ j).toReal ≤ C * max 1 (((j : ℝ) / k) ^ 3) := by
  obtain ⟨L, hm, hp, hL, hmass⟩ := hμ.2
  obtain ⟨Cu, Bu, hCu, hBu, hu⟩ := Probability.exists_slowlyVarying_potter_upper
    hm hp hL (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Cr, Br, hCr, hBr, hr⟩ := Probability.exists_slowlyVarying_potter_reverse
    hm hp hL (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  let B := max 1 (max Bu (max Br N))
  let C := max Cu Cr
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 < C := hCu.trans_le (le_max_left _ _)
  refine ⟨C, B, hC, hB, ?_⟩
  intro j k hj hk
  have hjp : (0 : ℝ) < j := hB.trans_le hj
  have hkp : (0 : ℝ) < k := hB.trans_le hk
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hjp.ne')
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hkp.ne')
  have hNj : N ≤ (j : ℝ) := (le_max_right Br N).trans
    ((le_max_right Bu (max Br N)).trans ((le_max_right 1 _).trans hj))
  have hLj : 0 < L j := hN _ hNj
  have heq : (μ k).toReal / (μ j).toReal =
      L k / L j * ((j : ℝ) / k) ^ 2 := by
    rw [hmass j hj1, hmass k hk1]
    field_simp
  rw [heq]
  rcases le_total j k with hjk | hkj
  · have hjBu : Bu ≤ (j : ℝ) := (le_max_left Bu _).trans ((le_max_right 1 _).trans hj)
    have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hpot := hu j k hjBu hjkR
    rw [Real.rpow_one] at hpot
    calc
      L k / L j * ((j : ℝ) / k) ^ 2 ≤
          (Cu * ((k : ℝ) / j)) * ((j : ℝ) / k) ^ 2 :=
        mul_le_mul_of_nonneg_right hpot (sq_nonneg _)
      _ = Cu * ((j : ℝ) / k) := by field_simp
      _ ≤ Cu * 1 := mul_le_mul_of_nonneg_left ((div_le_one hkp).mpr hjkR) hCu.le
      _ ≤ C * max 1 (((j : ℝ) / k) ^ 3) := by
        apply mul_le_mul (le_max_left _ _) (le_max_left _ _) (by norm_num) hC.le
  · have hkBr : Br ≤ (k : ℝ) := (le_max_left Br N).trans
      ((le_max_right Bu _).trans ((le_max_right 1 _).trans hk))
    have hkjR : (k : ℝ) ≤ j := by exact_mod_cast hkj
    have hpot := hr k j hkBr hkjR
    rw [Real.rpow_one] at hpot
    calc
      L k / L j * ((j : ℝ) / k) ^ 2 ≤
          (Cr * ((j : ℝ) / k)) * ((j : ℝ) / k) ^ 2 :=
        mul_le_mul_of_nonneg_right hpot (sq_nonneg _)
      _ = Cr * (((j : ℝ) / k) ^ 3) := by ring
      _ ≤ C * max 1 (((j : ℝ) / k) ^ 3) :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) hC.le

/-- The deterministic domination needed in blueprint Lemma 5. The constant
may depend on `δ`, but is independent of `x` and of the atom `k`. -/
theorem step_mass_ratio_bounded (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, δ * x < k →
      (μ (k + 1)).toReal / (μ (⌈x⌉₊ + 1)).toReal ≤ C := by
  obtain ⟨C, B, hC, hB, hmass⟩ := local_mass_ratio_le μ hμ
  refine ⟨C * max 1 ((3 / δ) ^ 3), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop B,
    eventually_ge_atTop (B / δ)] with x hx1 hxB hxδ
  intro k hk
  have hx0 : 0 ≤ x := by linarith
  have hj : B ≤ ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil x]
  have hkB : B ≤ ((k + 1 : ℕ) : ℝ) := by
    have := (div_le_iff₀ hδ).mp hxδ
    push_cast
    linarith
  have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hratio : ((⌈x⌉₊ + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 3 / δ := by
    apply (div_le_div_iff₀ hkp hδ).mpr
    have hceil := Nat.ceil_lt_add_one hx0
    push_cast at *
    nlinarith
  exact (hmass _ _ hj hkB).trans (mul_le_mul_of_nonneg_left
    (max_le_max_left 1 (pow_le_pow_left₀ (by positivity) hratio 3)) hC.le)

end CriticalTrees.Cauchy
