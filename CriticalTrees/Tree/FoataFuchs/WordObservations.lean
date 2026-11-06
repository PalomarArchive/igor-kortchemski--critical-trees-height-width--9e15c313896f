module

public import CriticalTrees.Tree.FoataFuchs.SamplingThinning

/-! # Finite observations of the actual word prefixes -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

def wordObservation (d : Fin n → ℕ) (j : ℕ) (hj : j ≤ n - 1)
    (w : WordSpace d) : Fin j → Fin n :=
  fun k => w.val ⟨k.val, Nat.lt_of_lt_of_le k.isLt hj⟩

theorem ofFn_wordObservation (d : Fin n → ℕ) (j : ℕ) (hj : j ≤ n - 1)
    (w : WordSpace d) :
    List.ofFn (wordObservation d j hj w) = (List.ofFn w.val).take j := by
  apply List.ext_getElem (by simp [min_eq_left hj])
  intro k hk hk'
  simp only [List.getElem_ofFn, List.getElem_take, wordObservation]

theorem wordObservation_eq_iff (d : Fin n → ℕ) (j : ℕ) (hj : j ≤ n - 1)
    (w : WordSpace d) (b : Fin j → Fin n) :
    wordObservation d j hj w = b ↔ w ∈ prefixFinset d (List.ofFn b) := by
  rw [← List.ofFn_injective.eq_iff, ofFn_wordObservation]
  simp only [mem_prefixFinset, prefixEvent, Set.mem_ofPred_eq, List.length_ofFn]

theorem wordObservation_coord (d : Fin n → ℕ) (j : ℕ) (hj : j ≤ n - 1)
    (x y : WordSpace d) (hxy : wordObservation d j hj x = wordObservation d j hj y)
    (k : Fin (n - 1)) (hk : k.val < j) : x.val k = y.val k := by
  exact congrFun hxy ⟨k.val, hk⟩

theorem wordObservation_mono (d : Fin n → ℕ) (i j : ℕ)
    (hi : i ≤ n - 1) (hj : j ≤ n - 1) (hij : i ≤ j) (x y : WordSpace d)
    (hxy : wordObservation d j hj x = wordObservation d j hj y) :
    wordObservation d i hi x = wordObservation d i hi y := by
  funext k
  apply wordObservation_coord d j hj x y hxy
  exact Nat.lt_of_lt_of_le k.isLt hij

theorem goodPosition_iff_of_observation_eq (d : Fin n → ℕ) (K j : ℕ)
    (hj : j ≤ n - 1) (x y : WordSpace d)
    (hxy : wordObservation d j hj x = wordObservation d j hj y)
    (k : Fin (n - 1)) (hk : k.val < j) :
    GoodPosition d K x k ↔ GoodPosition d K y k := by
  have hcoord := wordObservation_coord d j hj x y hxy
  have hrepeat : IsRepeat x.val k ↔ IsRepeat y.val k := by
    constructor
    · rintro ⟨a, ha, heq⟩
      refine ⟨a, ha, ?_⟩
      rw [← hcoord a (Nat.lt_trans ha hk), ← hcoord k hk]
      exact heq
    · rintro ⟨a, ha, heq⟩
      refine ⟨a, ha, ?_⟩
      rw [hcoord a (Nat.lt_trans ha hk), hcoord k hk]
      exact heq
  simp only [GoodPosition, hcoord k hk, hrepeat]

end CriticalTrees.FoataFuchs
