module

public import CriticalTrees.Tree.FoataFuchs.WordMeasure
public import CriticalTrees.Probability.UniformTransport
public import CriticalTrees.Probability.BernoulliBlocks

/-! # The actual uniform word law and source good-position events -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

noncomputable def uniformWordLaw (d : Fin n → ℕ) : Measure (WordSpace d) :=
  Measure.uniformOfFinset Finset.univ

def prefixEvent (d : Fin n → ℕ) (p : List (Fin n)) : Set (WordSpace d) :=
  {w | (List.ofFn w.val).take p.length = p}

/-- Exactly the two source conditions: a low-degree label and global novelty. -/
def GoodPosition (d : Fin n → ℕ) (K : ℕ) (w : WordSpace d)
    (k : Fin (n - 1)) : Prop := d (w.val k) ≤ K ∧ ¬ IsRepeat w.val k

end CriticalTrees.FoataFuchs
