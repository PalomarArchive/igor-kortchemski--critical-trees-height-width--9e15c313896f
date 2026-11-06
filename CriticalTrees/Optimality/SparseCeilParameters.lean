module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Ceiling arithmetic for the sparse-support construction -/

@[expose] public section

namespace CriticalTrees.Optimality

noncomputable def sparseCeilSize (δ : ℝ) (n : ℕ) : ℕ := Nat.ceil ((n : ℝ) / δ)

theorem sparseCeil_bounds {δ : ℝ} (hδ : 0 < δ) (hδone : δ < 1)
    {n : ℕ} (hn : 0 < n) :
    n < sparseCeilSize δ n ∧
      (n : ℝ) ≤ δ * (sparseCeilSize δ n : ℝ) ∧
      δ * (sparseCeilSize δ n : ℝ) < (n : ℝ) + δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hceil : (n : ℝ) / δ ≤ (sparseCeilSize δ n : ℝ) := Nat.le_ceil _
  have hlower : (n : ℝ) ≤ δ * (sparseCeilSize δ n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hceil
  have hceilupper : (sparseCeilSize δ n : ℝ) < (n : ℝ) / δ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hnR.le hδ.le)
  have hupper : δ * (sparseCeilSize δ n : ℝ) < (n : ℝ) + δ := by
    have h := mul_lt_mul_of_pos_left hceilupper hδ
    have heq : δ * ((n : ℝ) / δ + 1) = (n : ℝ) + δ := by
      field_simp [ne_of_gt hδ]
    rwa [heq] at h
  refine ⟨?_, hlower, hupper⟩
  apply Nat.lt_ceil.mpr
  apply (lt_div_iff₀ hδ).mpr
  simpa only [mul_one] using mul_lt_mul_of_pos_left hδone hnR

/-- Both lattice targets and all strict inequalities required by the local
deviation lemma hold at the ceiling size. -/
theorem sparseCeil_parameters {δ : ℝ} (hδ : 0 < δ) (hδone : δ < 1)
    {n : ℕ} (hn : 3 ≤ n) :
    let m := sparseCeilSize δ n
    let s := δ - (n : ℝ) / (m : ℝ)
    let r := δ - 1 / (m : ℝ)
    0 ≤ s ∧ s < δ ∧ max s (δ / 2) < r ∧ r ≤ δ ∧
      -(δ - r) * (m : ℝ) = -1 ∧
      -(δ - s) * (m : ℝ) = -(n : ℝ) ∧
      (r - s) * (m : ℝ) = (n : ℝ) - 1 := by
  let m : ℝ := (sparseCeilSize δ n : ℝ)
  let s : ℝ := δ - (n : ℝ) / m
  let r : ℝ := δ - 1 / m
  change 0 ≤ s ∧ s < δ ∧ max s (δ / 2) < r ∧ r ≤ δ ∧
    -(δ - r) * m = -1 ∧ -(δ - s) * m = -(n : ℝ) ∧ (r - s) * m = (n : ℝ) - 1
  obtain ⟨hmn, hlower, _⟩ := sparseCeil_bounds hδ hδone (show 0 < n by omega)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  change (n : ℝ) ≤ δ * m at hlower
  have hmpos : 0 < m := by
    dsimp [m]
    exact_mod_cast (show 0 < sparseCeilSize δ n by omega)
  have hnm : (n : ℝ) / m ≤ δ := (div_le_iff₀ hmpos).mpr (by nlinarith [hlower])
  have hnfrac : 0 < (n : ℝ) / m := div_pos (by linarith) hmpos
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hsδ : s < δ := by dsimp [s]; linarith
  have hfrac : 1 / m < (n : ℝ) / m := div_lt_div_of_pos_right (by linarith) hmpos
  have hsr : s < r := by dsimp [s, r]; linarith
  have hone : 1 / m < δ / 2 := (div_lt_iff₀ hmpos).mpr (by nlinarith [hlower])
  have hrhalf : δ / 2 < r := by dsimp [r]; linarith
  have hrδ : r ≤ δ := by dsimp [r]; linarith [one_div_pos.mpr hmpos]
  have hrid : (δ - r) * m = 1 := by
    calc
      _ = (1 / m) * m := by dsimp [r]; ring
      _ = 1 := div_mul_cancel₀ _ (ne_of_gt hmpos)
  have hsid : (δ - s) * m = (n : ℝ) := by
    calc
      _ = ((n : ℝ) / m) * m := by dsimp [s]; ring
      _ = _ := div_mul_cancel₀ _ (ne_of_gt hmpos)
  refine ⟨hs0, hsδ, max_lt hsr hrhalf, hrδ, ?_, ?_, ?_⟩ <;> nlinarith only [hrid, hsid]

/-- The factor ten provides strict slack for the source's strict maximal-degree event. -/
theorem sparseCeil_strict_threshold {δ : ℝ} (hδ : 0 < δ) (hδone : δ < 1)
    {n : ℕ} (hn : 3 ≤ n) {F : ℝ} (hF : 10 / δ < F) :
    (sparseCeilSize δ n : ℝ) / F < (n : ℝ) := by
  obtain ⟨_, _, hupper⟩ := sparseCeil_bounds hδ hδone (show 0 < n by omega)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hFpos : 0 < F := lt_trans (by positivity) hF
  have hFδ : 10 < F * δ := (div_lt_iff₀ hδ).mp hF
  have hprod : 10 * (n : ℝ) < (n : ℝ) * (F * δ) := by
    simpa only [mul_comm 10 (n : ℝ)] using mul_lt_mul_of_pos_left hFδ (by linarith : (0 : ℝ) < n)
  have hδm : δ * (sparseCeilSize δ n : ℝ) < 10 * (n : ℝ) := by linarith
  apply (div_lt_iff₀ hFpos).mpr
  apply (mul_lt_mul_iff_left₀ hδ).mp
  nlinarith only [hδm, hprod]

end CriticalTrees.Optimality
