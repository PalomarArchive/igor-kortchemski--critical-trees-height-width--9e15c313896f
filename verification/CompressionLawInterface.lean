module

import CriticalTrees.Law.Labeling
import CriticalTrees.Tree.Compression
import Mathlib.MeasureTheory.Measure.Prod

open CriticalTrees MeasureTheory

#check ∀ {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
  Measure.map (fun T : LabeledTree n => T.relabel σ)
    (Measure.uniformOfFinset (Law.degreeFinset d)) =
      Measure.uniformOfFinset (Law.degreeFinset (Compression.transportedDegrees d σ))

#check ∀ {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
  Measure.map LabeledTree.height (Measure.uniformOfFinset (Law.degreeFinset d)) =
    Measure.map LabeledTree.height
      (Measure.uniformOfFinset (Law.degreeFinset (Compression.transportedDegrees d σ)))

-- An explicit graph coupling; probability normalization requires a nonempty
-- starting fibre and is tracked separately from these all-fibre identities.
#check ∀ {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
  let ν := Measure.map (fun T : LabeledTree n => (T, T.relabel σ))
    (Measure.uniformOfFinset (Law.degreeFinset d))
  Measure.map Prod.fst ν = Measure.uniformOfFinset (Law.degreeFinset d) ∧
  Measure.map Prod.snd ν =
    Measure.uniformOfFinset (Law.degreeFinset (Compression.transportedDegrees d σ)) ∧
  (∀ᵐ p ∂ν, p.1.height = p.2.height)
