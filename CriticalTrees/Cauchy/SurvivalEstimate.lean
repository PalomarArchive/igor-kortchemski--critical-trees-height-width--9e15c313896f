module

public import CriticalTrees.Cauchy.ResidualBounds

/-! # The first Nagaev--Wachtel survival estimate

The source `lem:1` estimate is proved for every non-unary critical offspring
law and includes index zero. Its Cauchy-domain applications still require the
separate scale-function and local-Cauchy semantic bridges.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

theorem survival_ratio_bound (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (n : ℕ) :
    (1 / (1 - ell μ (survival μ n))) *
      (ell μ (survival μ n) / ell μ (survival μ (n + 1))) ≤
        1 + (2 / (1 - (μ 0).toReal) ^ 2) * ell μ (survival μ n) := by
  let q := survival μ n
  let t := ell μ q
  let u := ell μ (survival μ (n + 1))
  have hq : 0 < q := survival_pos μ hm n
  have ht : 0 < t := ell_pos μ hm hne hq (survival_le_one μ n)
  have htbound : t ≤ (μ 0).toReal := ell_le_zero_atom μ hm hq.le (survival_le_one μ n)
  have hone : 0 < 1 - t := sub_pos.mpr (htbound.trans_lt (zero_atom_lt_one μ hm))
  have hcross := ell_cross_le μ hm (survival_nonneg μ (n + 1))
    (antitone_survival μ (Nat.le_succ n)) (survival_le_one μ n)
  have hcross' : q * (1 - t) * t ≤ q * u := by
    calc
      _ = survival μ (n + 1) * t := congrArg (fun x => x * t) (survival_succ μ n).symm
      _ ≤ _ := hcross
  have hlow : (1 - t) * t ≤ u := by nlinarith only [hcross', hq]
  have hratio : t / u ≤ 1 / (1 - t) := by
    calc
      _ ≤ t / ((1 - t) * t) := div_le_div_of_nonneg_left ht.le (mul_pos hone ht) hlow
      _ = _ := by field_simp [ne_of_gt ht, ne_of_gt hone]
  change (1 / (1 - t)) * (t / u) ≤ 1 + (2 / (1 - (μ 0).toReal) ^ 2) * t
  calc
    _ ≤ (1 / (1 - t)) * (1 / (1 - t)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 1 / (1 - t) ^ 2 := by rw [div_mul_div_comm, one_mul, pow_two]
    _ ≤ _ := Probability.one_sub_inv_sq_le_linear (zero_atom_lt_one μ hm) ht.le htbound

theorem exists_survival_ratio_bound (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (1 / (1 - ell μ (survival μ n))) *
        (ell μ (survival μ n) / ell μ (survival μ (n + 1))) ≤
          1 + C * ell μ (survival μ n) := by
  refine ⟨2 / (1 - (μ 0).toReal) ^ 2, ?_, survival_ratio_bound μ hm hne⟩
  exact div_pos (by norm_num) (pow_pos (sub_pos.mpr (zero_atom_lt_one μ hm)) 2)

end CriticalTrees.Cauchy
