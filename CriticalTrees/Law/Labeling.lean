module

public import CriticalTrees.Law.Conditioned
public import CriticalTrees.Tree.LabeledPlane
public import CriticalTrees.Probability.UniformFiber
public import Mathlib.Data.Fintype.Sigma

/-!
# Uniform labelling followed by forgetting sibling order

The sampling construction first draws a plane tree with its actual size-law
mass, then draws uniformly from all bijective labellings of its vertices.
The rooted labelled law is the pushforward by the actual forget-order map.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees

namespace LabeledPlaneTree

variable {n : ℕ}

/-- Decompose the actual structure into its plane shape and vertex labelling. -/
def sigmaEquiv (n : ℕ) :
    LabeledPlaneTree n ≃ Σ t : {t : PlaneTree // t.size = n}, t.val.Vertex ≃ Fin n where
  toFun p := ⟨⟨p.tree, p.size_eq⟩, p.label⟩
  invFun p := ⟨p.1.val, p.1.property, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (LabeledPlaneTree n) := by
  let : Finite {t : PlaneTree // t.size = n} := (PlaneTree.finite_size_eq n).to_subtype
  exact Finite.of_equiv _ (sigmaEquiv n).symm

instance : MeasurableSpace (LabeledPlaneTree n) := ⊤
instance : MeasurableSingletonClass (LabeledPlaneTree n) := ⟨fun _ => trivial⟩

end LabeledPlaneTree

namespace LabeledTree

instance {n : ℕ} : MeasurableSpace (LabeledTree n) := ⊤
instance {n : ℕ} : MeasurableSingletonClass (LabeledTree n) := ⟨fun _ => trivial⟩

end LabeledTree

namespace Law

noncomputable section

/-- All bijective vertex labellings of this fixed plane tree. -/
def labelings {n : ℕ} (t : PlaneTree) (ht : t.size = n) : Finset (LabeledPlaneTree n) := by
  classical
  exact Finset.univ.image (fun l : t.Vertex ≃ Fin n => ⟨t, ht, l⟩)

/-- Uniformly label the actual vertex occurrences of a fixed shape. -/
def uniformLabelLaw {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    Measure (LabeledPlaneTree n) := Measure.uniformOfFinset (labelings t ht)

/-- Draw the conditioned plane tree, then draw a uniform bijective labelling. -/
def labeledPlaneLaw (μ : PMF ℕ) (n : ℕ) : Measure (LabeledPlaneTree n) :=
  Measure.sum fun t : {t : PlaneTree // t.size = n} =>
    sizeLaw μ n {t.val} • uniformLabelLaw t.val t.property

/-- Forget sibling order after performing the actual uniform-labelling experiment. -/
def labeledTreeLaw (μ : PMF ℕ) (n : ℕ) : Measure (LabeledTree n) :=
  Measure.map LabeledPlaneTree.forget (labeledPlaneLaw μ n)

/-- The exact vector of labelled offspring degrees, retaining all labels. -/
def degreeEvent {n : ℕ} (d : Fin n → ℕ) : Set (LabeledTree n) := {T | T.degree = d}

def degreeFinset {n : ℕ} (d : Fin n → ℕ) : Finset (LabeledTree n) :=
  @Finset.filter _ (fun T : LabeledTree n => T.degree = d) (Classical.decPred _)
    (@Finset.univ _ (Fintype.ofFinite _))

end
end Law
end CriticalTrees
