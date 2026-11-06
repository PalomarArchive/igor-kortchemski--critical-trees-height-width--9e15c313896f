module

public import CriticalTrees.Tree.FoataFuchs.Word

/-! # Stable compression satisfies the word interface -/

@[expose] public section

namespace CriticalTrees.Compression

theorem positiveCount_transportedDegrees {n : ℕ} (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    positiveCount (transportedDegrees d σ) = positiveCount d := by
  classical
  unfold positiveCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (σ.symm.subtypeEquiv (fun _ => Iff.rfl))

end CriticalTrees.Compression

namespace CriticalTrees.FoataFuchs

theorem isCompressed_transport {n : ℕ} (d : Fin n → ℕ) :
    IsCompressed (Compression.transportedDegrees d (Compression.permutation d)) := by
  intro i
  rw [Compression.positiveCount_transportedDegrees]
  exact Compression.permutation_symm_positive_iff d i

theorem validDegree_transport {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d)
    (σ : Equiv.Perm (Fin n)) : ValidDegree (Compression.transportedDegrees d σ) :=
  Compression.transportedDegrees_sum_add_one d σ hd

end CriticalTrees.FoataFuchs
