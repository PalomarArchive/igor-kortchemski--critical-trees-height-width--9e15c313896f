module

public import CriticalTrees.Probability.BernoulliBlocks
public import Mathlib.Logic.Equiv.Prod

/-! # Regrouping a finite iid coin sample into consecutive blocks -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.Probability

/-- Consecutive row-major grouping, with the actual finite-index equivalence. -/
def coinBlocksEquiv (m ℓ : ℕ) : (Fin (m * ℓ) → Bool) ≃ (Fin m → Fin ℓ → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin m) (Fin ℓ) Bool)

@[simp] theorem coinBlocksEquiv_apply (m ℓ : ℕ) (b : Fin (m * ℓ) → Bool)
    (i : Fin m) (j : Fin ℓ) : coinBlocksEquiv m ℓ b i j = b (finProdFinEquiv (i,j)) := rfl

theorem map_boolBlockLaw_coinBlocks (coin : PMF Bool) (m ℓ : ℕ) :
    Measure.map (coinBlocksEquiv m ℓ) (boolBlockLaw coin (m * ℓ)) =
      boolBlocksLaw coin m ℓ := by
  classical
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  have hpre : (coinBlocksEquiv m ℓ) ⁻¹' {b} = {(coinBlocksEquiv m ℓ).symm b} := by
    ext x
    exact (coinBlocksEquiv m ℓ).eq_symm_apply.symm
  rw [hpre]
  simp only [boolBlockLaw, boolBlocksLaw, Measure.pi_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [← Fintype.prod_prod_type' (fun i j => coin (b i j))]
  simpa [coinBlocksEquiv, Equiv.arrowCongr, Equiv.curry, Function.uncurry] using (finProdFinEquiv.prod_comp
    (fun k => coin ((coinBlocksEquiv m ℓ).symm b k))).symm

end CriticalTrees.Probability
