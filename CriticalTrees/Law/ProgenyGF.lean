module

public import CriticalTrees.Law.Conditioned
public import CriticalTrees.Law.CriticalSupport
public import CriticalTrees.LocallyFinite.Normalization
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# First-generation decomposition of the size generating function

`progenyGF μ s = ∑_t w(t) s^{|t|}` is the total-progeny generating function of the Bienaymé
tree. It satisfies `F(s) = s ∑_k μ(k) F(s)^k` in `ℝ≥0∞` (first-generation decomposition), and
equals `∑_k sizeMass μ k s^k`.
-/

@[expose] public section
open scoped ENNReal
namespace CriticalTrees.Law

noncomputable section

/-- Sum over `k`-tuples of a product of one-variable weights. -/
theorem tsum_fin_prod {α : Type*} (f : α → ℝ≥0∞) (k : ℕ) :
    ∑' g : Fin k → α, ∏ i, f (g i) = (∑' a, f a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => α)).tsum_eq, ENNReal.tsum_prod', pow_succ',
      ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun g => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- Sum over finite lists of a product weight. -/
theorem tsum_list_prod {α : Type*} (p : ℕ → ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∑' ts : List α, p ts.length * (ts.map f).prod = ∑' k, p k * (∑' a, f a) ^ k := by
  rw [← (List.equivSigmaTuple (α := α)).symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  rw [← tsum_fin_prod f k, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  simp [List.equivSigmaTuple, ← List.prod_ofFn, List.map_ofFn, Function.comp_def]

/-- The total-progeny generating function `∑_t w(t) s^{|t|}` over plane trees. -/
def progenyGF (μ : PMF ℕ) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PlaneTree, t.weight μ * s ^ t.size

private theorem pow_sum_map_size (s : ℝ≥0∞) (ts : List PlaneTree) :
    s ^ (ts.map PlaneTree.size).sum = (ts.map fun t => s ^ t.size).prod := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [pow_add, ih]

private theorem term_node (μ : PMF ℕ) (s : ℝ≥0∞) (ts : List PlaneTree) :
    (PlaneTree.node ts).weight μ * s ^ (PlaneTree.node ts).size =
      s * (μ ts.length * (ts.map fun t => t.weight μ * s ^ t.size).prod) := by
  rw [PlaneTree.weight_node, PlaneTree.size_node, pow_add, pow_one, pow_sum_map_size,
    List.prod_map_mul]
  ring

/-- First-generation decomposition: `F(s) = s ∑_k μ(k) F(s)^k` in `ℝ≥0∞`. -/
theorem progenyGF_eq (μ : PMF ℕ) (s : ℝ≥0∞) :
    progenyGF μ s = s * ∑' k : ℕ, μ k * progenyGF μ s ^ k := by
  conv_lhs => rw [progenyGF, ← PlaneTree.equivChildren.symm.tsum_eq]
  simp_rw [show ∀ ts : List PlaneTree, PlaneTree.equivChildren.symm ts = PlaneTree.node ts from
    fun _ => rfl, term_node]
  rw [ENNReal.tsum_mul_left, tsum_list_prod μ (fun t : PlaneTree => t.weight μ * s ^ t.size)]
  rfl

/-- The generating function of the total weights of the size classes. -/
theorem progenyGF_eq_tsum_sizeMass (μ : PMF ℕ) (s : ℝ≥0∞) :
    progenyGF μ s = ∑' k : ℕ, sizeMass μ k * s ^ k := by
  simp only [sizeMass, treeMass, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, progenyGF]
  refine tsum_congr fun t => ?_
  rw [tsum_eq_single t.size]
  · simp
  · intro k hk
    simp [Ne.symm hk]

/-- The total weight of the plane trees is the total of the size masses. -/
theorem tsum_sizeMass_eq_tsum_weight (μ : PMF ℕ) :
    ∑' k : ℕ, sizeMass μ k = ∑' t : PlaneTree, t.weight μ := by
  simpa [progenyGF] using (progenyGF_eq_tsum_sizeMass μ 1).symm

theorem tsum_sizeMass_le_one (μ : PMF ℕ) : ∑' k : ℕ, sizeMass μ k ≤ 1 := by
  rw [tsum_sizeMass_eq_tsum_weight]
  simpa [PMF.toMeasure_apply_singleton] using
    LocallyFinite.tsum_weight_le_one μ.toMeasure

/-- For a critical non-unary law, the size masses sum to one (almost sure finiteness). -/
theorem tsum_sizeMass_eq_one {μ : PMF ℕ} (hm : IsCritical μ) (hne : μ 1 ≠ 1) :
    ∑' k : ℕ, sizeMass μ k = 1 := by
  rw [tsum_sizeMass_eq_tsum_weight]
  have hmean : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := by
    rw [MeasureTheory.lintegral_countable']
    simpa [PMF.toMeasure_apply_singleton] using hm.le
  have := LocallyFinite.tsum_weight_eq_one μ.toMeasure hmean
    (by simpa [PMF.toMeasure_apply_singleton] using hne)
  simpa [PMF.toMeasure_apply_singleton] using this

end
end CriticalTrees.Law
