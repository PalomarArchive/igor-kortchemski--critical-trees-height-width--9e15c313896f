# Sealing re-audit: `thm:heightCauchy0`, `cor:width` — 6 November 2026

Reviewer: Claude Sonnet subagent, author of none of the code. **Seal PASS; axioms PASS** for
`key_thm_heightCauchy` and `key_cor_width` (rerun by the reviewer: `propext`,
`Classical.choice`, `Quot.sound`; outputs `heightCauchy-axioms-output.txt`,
`cor-width-axioms-output.txt`). Diff of `Cauchy/KeyMainStatements.lean` since `4497a1f`: two
imports and two `sorry → exact` lines; providers identical. No forbidden tokens. The
conditional hypotheses of the height provider are discharged by the sealed `thm:dTVLoc` and by
`forest_height_upper/lower` (criticality only). No hidden hypotheses or vacuity found.

Departures from the source proof (760–800), all present and sound:
1. Hub depth via reversed weak records and a total-progeny generating-function bound
   (no KR19 Theorem 2 / exponential limit, no Darling or Rogozin).
2. `eq:boundH` and the width bound corrected by $+1$ (findings R1, R12).
3. Right forest contained in the first $\lceil 2b_n\rceil$ excursions (repairs R3).
4. Left forest by mirror symmetry of the genuine conditioned law plus TV transfers
   (the unproved artificial-tree symmetry is not used).
5. No scalar Cauchy limit: drift-scale maximal weak law (avoids the false claim of R13).
6. Width through the breadth-first path, by equality of exploration laws (R11).
Provers: Claude Sonnet (height and width assembly), Kimi K3.1 Pro (forest height law),
GPT 6.1 Sol (marked-forest decomposition, Le Gall formula).
