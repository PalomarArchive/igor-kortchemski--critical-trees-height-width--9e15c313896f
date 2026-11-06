module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # A uniform characteristic-function bound from two adjacent atoms

Removing equal masses from two atoms gives an explicit contraction. The
quadratic bound on the whole lattice Fourier interval will also control the
tails in the quantitative local limit theorem.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CriticalTrees.Probability

theorem norm_weighted_tsum_le_pair {α : Type*} (w : α → ℝ)
    (hw : Summable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑' x, w x = 1)
    (f : α → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {a b : α} (hab : a ≠ b)
    {γ : ℝ} (hγ : 0 ≤ γ) (ha : γ ≤ w a) (hb : γ ≤ w b) :
    ‖∑' x, w x • f x‖ ≤ γ * ‖f a + f b‖ + 1 - 2 * γ := by
  classical
  let q : α → ℝ := fun x => w x - (if x = a then γ else 0) -
    (if x = b then γ else 0)
  have hq0 : ∀ x, 0 ≤ q x := by
    intro x
    by_cases hxa : x = a
    · subst x; simpa [q, hab] using sub_nonneg.mpr ha
    · by_cases hxb : x = b
      · subst x; simpa [q, hab.symm] using sub_nonneg.mpr hb
      · simpa [q, hxa, hxb] using hw0 x
  have hq : Summable q := (hw.sub (hasSum_ite_eq a γ).summable).sub
    (hasSum_ite_eq b γ).summable
  have hqsum : ∑' x, q x = 1 - 2 * γ := by
    dsimp [q]
    rw [(hw.sub (hasSum_ite_eq a γ).summable).tsum_sub
      (hasSum_ite_eq b γ).summable, hw.tsum_sub (hasSum_ite_eq a γ).summable]
    simp [hw1]; ring
  have hqn : Summable (fun x => ‖q x • f x‖) := hq.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun x => by
      rw [norm_smul, Real.norm_of_nonneg (hq0 x)]
      exact mul_le_of_le_one_right (hq0 x) (hf x))
  have hqbound : ‖∑' x, q x • f x‖ ≤ 1 - 2 * γ := by
    apply (norm_tsum_le_tsum_norm hqn).trans
    rw [← hqsum]
    apply hqn.tsum_le_tsum _ hq
    intro x
    rw [norm_smul, Real.norm_of_nonneg (hq0 x)]
    exact mul_le_of_le_one_right (hq0 x) (hf x)
  have hs : (∑' x, w x • f x) =
      (∑' x, q x • f x) + γ • (f a + f b) := by
    have heq : (fun x => w x • f x) = fun x => q x • f x +
        (if x = a then γ • f a else 0) + (if x = b then γ • f b else 0) := by
      funext x
      dsimp [q]
      split_ifs <;> subst_vars <;> simp_all <;> ring
    rw [heq, (hqn.of_norm.add (hasSum_ite_eq a (γ • f a)).summable).tsum_add
      (hasSum_ite_eq b (γ • f b)).summable,
      hqn.of_norm.tsum_add (hasSum_ite_eq a (γ • f a)).summable]
    simp [smul_add, add_assoc]
  rw [hs]
  calc
    _ ≤ ‖∑' x, q x • f x‖ + ‖γ • (f a + f b)‖ := norm_add_le _ _
    _ ≤ (1 - 2 * γ) + γ * ‖f a + f b‖ := by
      rw [norm_smul, Real.norm_of_nonneg hγ]
      exact add_le_add hqbound le_rfl
    _ = _ := by ring

noncomputable def integerCharFun (p : PMF ℤ) (t : ℝ) : ℂ :=
  ∫ z : ℤ, Complex.exp ((t : ℂ) * z * Complex.I) ∂p.toMeasure

theorem norm_integerCharFun_le_pair (p : PMF ℤ) {γ : ℝ}
    (hγ : 0 ≤ γ) (ha : γ ≤ (p (-1)).toReal) (hb : γ ≤ (p 0).toReal)
    (t : ℝ) :
    ‖integerCharFun p t‖ ≤ γ * ‖Complex.exp (-(t : ℂ) * Complex.I) + 1‖ + 1 - 2 * γ := by
  have hs : Summable (fun z => (p z).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hs1 : ∑' z, (p z).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun z => p.apply_ne_top z), p.tsum_coe]
    simp
  have hi : Integrable (fun z : ℤ => Complex.exp ((t : ℂ) * z * Complex.I)) p.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by simp [Complex.norm_exp])
  rw [integerCharFun, p.integral_eq_tsum _ hi]
  simpa using norm_weighted_tsum_le_pair (fun z => (p z).toReal) hs
    (fun _ => ENNReal.toReal_nonneg) hs1
    (fun z : ℤ => Complex.exp ((t : ℂ) * z * Complex.I))
    (fun z => by simp [Complex.norm_exp]) (a := -1) (b := 0) (by norm_num) hγ ha hb

theorem norm_exp_neg_mul_I_add_one (t : ℝ) (ht : |t| ≤ Real.pi) :
    ‖Complex.exp (-(t : ℂ) * Complex.I) + 1‖ = 2 * Real.cos (t / 2) := by
  have hc : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hs : ‖Complex.exp (-(t : ℂ) * Complex.I) + 1‖ ^ 2 =
      (2 * Real.cos (t / 2)) ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
    have hcos := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq t]

  nlinarith [norm_nonneg (Complex.exp (-(t : ℂ) * Complex.I) + 1)]

/-- Adjacent atoms give a quadratic contraction uniformly over the entire
fundamental Fourier interval, independently of all other atom masses. -/
theorem norm_integerCharFun_le_quadratic (p : PMF ℤ) {γ : ℝ}
    (hγ : 0 ≤ γ) (ha : γ ≤ (p (-1)).toReal) (hb : γ ≤ (p 0).toReal)
    {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖integerCharFun p t‖ ≤ 1 - γ / Real.pi ^ 2 * t ^ 2 := by
  have hhalf : |t / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Real.pi_pos]
  calc
    _ ≤ γ * ‖Complex.exp (-(t : ℂ) * Complex.I) + 1‖ + 1 - 2 * γ :=
      norm_integerCharFun_le_pair p hγ ha hb t
    _ = γ * (2 * Real.cos (t / 2)) + 1 - 2 * γ := by
      rw [norm_exp_neg_mul_I_add_one t ht]
    _ ≤ γ * (2 * (1 - 2 / Real.pi ^ 2 * (t / 2) ^ 2)) + 1 - 2 * γ := by
      gcongr
      exact Real.cos_le_one_sub_mul_cos_sq hhalf
    _ = _ := by ring

theorem norm_integerCharFun_le_exp (p : PMF ℤ) {γ : ℝ}
    (hγ : 0 ≤ γ) (ha : γ ≤ (p (-1)).toReal) (hb : γ ≤ (p 0).toReal)
    {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖integerCharFun p t‖ ≤ Real.exp (-(γ / Real.pi ^ 2 * t ^ 2)) := by
  apply (norm_integerCharFun_le_quadratic p hγ ha hb ht).trans
  simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(γ / Real.pi ^ 2 * t ^ 2))

end CriticalTrees.Probability
