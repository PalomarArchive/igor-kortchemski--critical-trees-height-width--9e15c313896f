module

public import CriticalTrees.Tree.FoataFuchs.PathSegments

/-! # Consecutive edges of the explicit Foata--Fuchs paths -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {α : Type*} {l : List α} {x y : α}

/-- Membership in `zip l l.tail` records an adjacent pair of list entries. -/
theorem mem_zip_tail_iff_getElem :
    (x, y) ∈ l.zip l.tail ↔
      ∃ (i : ℕ) (h : i + 1 < l.length),
        l[i]'(by omega) = x ∧ l[i + 1]'h = y := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hpair⟩
    have hnext : i + 1 < l.length := by
      simp only [List.length_zip, List.length_tail] at hi
      omega
    have hget : (l.zip l.tail)[i] = (l[i]'(by omega), l[i + 1]'hnext) := by
      simp
    rw [hget] at hpair
    exact ⟨i, hnext, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · rintro ⟨i, hnext, hix, hiy⟩
    have hi : i < (l.zip l.tail).length := by
      simp only [List.length_zip, List.length_tail]
      omega
    have hget : (l.zip l.tail)[i] = (l[i]'(by omega), l[i + 1]'hnext) := by
      simp
    exact ⟨i, hi, by rw [hget]; exact Prod.ext hix hiy⟩

end CriticalTrees.FoataFuchs

