module

public import CriticalTrees.Optimality.MaxDegreeRatio
public import CriticalTrees.Probability.IIDIntegerMap

/-! # The probability endgame for one sparse-support stage -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators

namespace CriticalTrees.Optimality

/-- An actual restricted-walk ratio and the selected new atom bound the lower
tail of the conditioned maximal degree. The atom and denominator are proved positive. -/
theorem sparse_stage_maxDegree_bound (μ : PMF ℕ) (m n : ℕ)
    (hm : Law.Admissible μ m) (hn : 3 ≤ n) (hmn : n < m)
    (δ : ℝ) (hδ : 0 < δ)
    (hatom : (μ n).toReal = δ / (2 * ((n : ℝ) - 1)))
    (hsupport : ∃ k ∈ {k : ℕ | k ≤ n - 1}, k ∈ μ.support)
    (a : ℝ) (_ha : 0 ≤ a) (ha : a < δ / (2 * (n : ℝ))) :
    let ρ := μ.filter {k : ℕ | k ≤ n - 1} hsupport
    0 < integerSumMass (ρ.map (fun k : ℕ => (k : ℤ) - 1)) (m - 1) (-(n : ℤ)) →
    integerSumMass (ρ.map (fun k : ℕ => (k : ℤ) - 1)) m (-1) /
        integerSumMass (ρ.map (fun k : ℕ => (k : ℤ) - 1)) (m - 1) (-(n : ℤ)) ≤ a →
    (Law.sizeLaw μ m {t : PlaneTree | t.maxDegree < n}).toReal ≤ 1 / (n : ℝ) := by
  intro ρ hden hratio
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hmnR : (n : ℝ) < m := by exact_mod_cast hmn
  have hnpos : (0 : ℝ) < n := by linarith
  have hweightpos : 0 < 2 * ((n : ℝ) - 1) := by linarith
  have hμreal : 0 < (μ n).toReal := by rw [hatom]; exact div_pos hδ hweightpos
  have hμpos : 0 < μ n := by
    apply pos_iff_ne_zero.mpr
    intro hz
    simp [hz] at hμreal
  have hPbridge := iid_nat_bridge_eq_shifted_integer_sum_mass ρ m (show 1 ≤ m by omega)
  have hcast : ((m - (n - 1) - 2 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) = -(n : ℤ) := by omega
  have hQbridge : ((Measure.pi (fun _ : Fin (m - 1) => ρ.toMeasure))
      {ω | (∑ i, ω i) = m - (n - 1) - 2}).toReal =
      integerSumMass (ρ.map (fun k : ℕ => (k : ℤ) - 1)) (m - 1) (-(n : ℤ)) := by
    simpa only [hcast] using iid_nat_sum_eq_shifted_integer_sum_mass ρ (m - 1) (m - (n - 1) - 2)
  have hQreal : 0 < ((Measure.pi (fun _ : Fin (m - 1) => ρ.toMeasure))
      {ω | (∑ i, ω i) = m - (n - 1) - 2}).toReal := by
    rw [hQbridge]
    exact hden
  have hQpos : 0 < (Measure.pi (fun _ : Fin (m - 1) => ρ.toMeasure))
      {ω | (∑ i, ω i) = m - (n - 1) - 2} := by
    apply pos_iff_ne_zero.mpr
    intro hz
    simp [hz] at hQreal
  have hnsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have htree := maxDegree_restricted_ratio_real μ m (n - 1) hm (by omega) hsupport
  dsimp only at htree
  have htree := htree (by simpa only [hnsub] using hμpos) hQpos
  rw [hnsub, hPbridge, hQbridge] at htree
  let P : ℝ := integerSumMass (ρ.map (fun k : ℕ => (k : ℤ) - 1)) m (-1)
  let Q : ℝ := integerSumMass (ρ.map (fun k : ℕ => (k : ℤ) - 1)) (m - 1) (-(n : ℤ))
  let b : ℝ := (m : ℝ) * (μ n).toReal
  have hb : 0 < b := mul_pos (by linarith) hμreal
  have hPQ : P ≤ a * Q := (div_le_iff₀ hden).mp hratio
  have hquot : P / (b * Q) ≤ a / b := by
    apply (div_le_div_iff₀ (mul_pos hb hden) hb).mpr
    have hmul := mul_le_mul_of_nonneg_right hPQ hb.le
    nlinarith only [hmul]
  have hatom_mul : (μ n).toReal * (2 * ((n : ℝ) - 1)) = δ :=
    (eq_div_iff (ne_of_gt hweightpos)).mp hatom
  have hb_lower : δ / 2 ≤ b := by
    have hmul := mul_le_mul_of_nonneg_right (show (n : ℝ) - 1 ≤ m by linarith) hμreal.le
    dsimp [b]
    nlinarith only [hmul, hatom_mul]
  have ha_mul : a * (2 * (n : ℝ)) < δ :=
    (lt_div_iff₀ (mul_pos (by norm_num) hnpos)).mp ha
  have hfinal : a / b < 1 / (n : ℝ) := by
    apply (div_lt_div_iff₀ hb hnpos).mpr
    nlinarith only [ha_mul, hb_lower]
  have hsets : {t : PlaneTree | t.maxDegree < n} = {t | t.maxDegree ≤ n - 1} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hsets]
  exact htree.trans (hquot.trans hfinal.le)

end CriticalTrees.Optimality
