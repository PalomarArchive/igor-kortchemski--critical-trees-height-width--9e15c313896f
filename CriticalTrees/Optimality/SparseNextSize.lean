module

public import CriticalTrees.Optimality.SparseCeilParameters
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Simultaneous next-size selection for sparse supports -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Optimality

theorem tendsto_sparseCeilSize_atTop {δ : ℝ} (hδ : 0 < δ) (hδone : δ < 1) :
    Tendsto (sparseCeilSize δ) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (sparseCeil_bounds hδ hδone (show 0 < n by omega)).1.le

theorem exists_sparse_next_size (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    {δ ε q : ℝ} (hδ : 0 < δ) (hδone : δ < 1) (_hε : 0 < ε)
    (hq : 0 < q) (hqone : q < 1) (K N : ℕ) :
    ∃ n : ℕ, 3 ≤ n ∧ K < n ∧ N < sparseCeilSize δ n ∧
      δ / ε ≤ (n : ℝ) - 1 ∧
      q ^ (n - 1 : ℕ) < δ / (2 * (n : ℝ)) ∧
      10 / δ < f (sparseCeilSize δ n) := by
  have hgeom : Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hq.le hqone
  have hpow : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q ^ n < δ * q / 2 :=
    hgeom.eventually_lt_const (by positivity)
  have hlarge : ∀ᶠ n : ℕ in atTop, δ / ε + 1 ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  have hfceil : Tendsto (fun n : ℕ => f (sparseCeilSize δ n)) atTop atTop :=
    hf.comp (tendsto_sparseCeilSize_atTop hδ hδone)
  have hF : ∀ᶠ n : ℕ in atTop, 10 / δ < f (sparseCeilSize δ n) :=
    hfceil.eventually_gt_atTop _
  have hall : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧ K < n ∧ N < sparseCeilSize δ n ∧ δ / ε ≤ (n : ℝ) - 1 ∧
        q ^ (n - 1 : ℕ) < δ / (2 * (n : ℝ)) ∧ 10 / δ < f (sparseCeilSize δ n) := by
    filter_upwards [eventually_ge_atTop 3, eventually_gt_atTop K,
      eventually_gt_atTop N, hlarge, hpow, hF] with n hn hK hN hlarge hpow hF
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp : q ^ (n - 1 : ℕ) * q = q ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rw [← hp] at hpow
    have hcancel : (n : ℝ) * q ^ (n - 1 : ℕ) < δ / 2 := by
      apply (mul_lt_mul_iff_left₀ hq).mp
      nlinarith only [hpow]
    refine ⟨hn, hK, hN.trans (sparseCeil_bounds hδ hδone (show 0 < n by omega)).1,
      by linarith, ?_, hF⟩
    apply (lt_div_iff₀ (mul_pos (by norm_num) hnR)).mpr
    nlinarith only [hcancel]
  exact hall.exists

end CriticalTrees.Optimality
