module

public import CriticalTrees.Tree.FoataFuchs.Word
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-! # Finite discrete Foata--Fuchs word spaces -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

noncomputable instance {d : Fin n → ℕ} : Fintype (WordSpace d) := by
  classical
  unfold WordSpace
  infer_instance

instance {d : Fin n → ℕ} : MeasurableSpace (WordSpace d) := ⊤
instance {d : Fin n → ℕ} : MeasurableSingletonClass (WordSpace d) := ⟨fun _ => trivial⟩

end CriticalTrees.FoataFuchs
