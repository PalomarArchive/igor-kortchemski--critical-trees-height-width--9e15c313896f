module

import CriticalTrees.Tree.FoataFuchs.Word

open scoped BigOperators

/-!
Statement-only early interface probe for the Foata--Fuchs fixed-degree word
space. These propositions are review targets, not assumed results. The
constructive nonemptiness proof is to concatenate `d i` copies of each label
in increasing `Fin n` order. Global repeat positions are defined against the
entire preceding prefix. -/

namespace CriticalTrees.FoataFuchsWordInterface

open CriticalTrees.FoataFuchs

-- Every valid degree vector has at least one word. The construction enumerates
-- the finite slots `(i, r)` with `r < d i` and projects to the label `i`.
#check @wordSpace_nonempty

-- The labels in the support of a fixed-degree word are exactly the
-- positive-degree labels already counted by Compression.positiveCount.
#check @wordSpace_supportCount

-- Every supported label contributes one first occurrence; all remaining
-- positions are global repeats. Thus the number of repeats is n-m-1, also
-- zero for the valid singleton where m=0 and the word is empty.
#check @repeatCount_eq_of_valid

-- A local spelling of the consequence useful to source-facing clients: each
-- label occurs with exactly its prescribed multiplicity, including zeros.
#check @wordSpace_count

end CriticalTrees.FoataFuchsWordInterface
