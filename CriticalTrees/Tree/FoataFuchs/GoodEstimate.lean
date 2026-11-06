module

public import CriticalTrees.Tree.FoataFuchs.SamplingBounds

/-! # Uniform conditional lower bound for low-degree first occurrences -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

theorem cond_uniformWordLaw_good_lower_bound (d : Fin n → ℕ) (hd : ValidDegree d)
    (K : ℕ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
    (p : List (Fin n)) (k : Fin (n - 1)) (hk : k.val = p.length)
    (hprefix : (k.val + 1 : ℝ) ≤ δ * n)
    (hp : 0 < uniformWordLaw d (prefixEvent d p)) :
    1 - β / (1 - δ) - δ * K / (1 - δ) ≤
      (ProbabilityTheory.cond (uniformWordLaw d) (prefixEvent d p)
        {w | GoodPosition d K w k}).toReal := by
  rw [cond_uniformWordLaw_good d hd K p k hk hp, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  let G : ℕ := ∑ i ∈ goodLabels d K p, d i
  let H : ℕ := ∑ i : Fin n, if K < d i then d i else 0
  let M : ℕ := n - 1 - p.length
  change 1 - β / (1 - δ) - δ * K / (1 - δ) ≤ (G : ℝ) / M
  have hn : 1 ≤ n := by have := k.isLt; omega
  have hpl : p.length ≤ n - 1 := by have := k.isLt; omega
  have hMnat : 0 < M := by dsimp [M]; have := k.isLt; omega
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast hMnat
  have hM : (M : ℝ) = (n : ℝ) - 1 - p.length := by
    dsimp [M]
    rw [Nat.cast_sub hpl, Nat.cast_sub hn]
    norm_num
  have hpδ : (p.length : ℝ) + 1 ≤ δ * n := by simpa only [hk] using hprefix
  have hδpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hden : (1 - δ) * n ≤ (M : ℝ) := by nlinarith
  have hdegree : (∑ i : Fin n, d i) = n - 1 := by
    unfold ValidDegree at hd
    omega
  have hNat := degree_mass_le_good_high_seen d K p
  rw [hdegree] at hNat
  have hReal : ((n - 1 : ℕ) : ℝ) ≤ (G : ℝ) + H + (K : ℝ) * p.length := by
    exact_mod_cast hNat
  rw [Nat.cast_sub hn] at hReal
  norm_num only [Nat.cast_one] at hReal
  have hH : (H : ℝ) ≤ β * n := by
    simpa only [H, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using hmass
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
  have hG : (M : ℝ) ≤ (G : ℝ) + (β + δ * K) * n := by
    nlinarith [mul_le_mul_of_nonneg_left (le_trans (by linarith :
      (p.length : ℝ) ≤ (p.length : ℝ) + 1) hpδ) hK]
  have hc : 0 ≤ β + δ * K := add_nonneg hβ (mul_nonneg hδ hK)
  have hratio : (β + δ * K) * n / (M : ℝ) ≤ (β + δ * K) / (1 - δ) := by
    apply (div_le_div_iff₀ hMpos hδpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hden hc]
  calc
    1 - β / (1 - δ) - δ * K / (1 - δ) =
        1 - (β + δ * K) / (1 - δ) := by rw [add_div]; ring
    _ ≤ 1 - (β + δ * K) * n / (M : ℝ) := sub_le_sub_left hratio 1
    _ ≤ (G : ℝ) / M := by
      apply (le_div_iff₀ hMpos).mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hMpos.ne']
      linarith

end CriticalTrees.FoataFuchs
