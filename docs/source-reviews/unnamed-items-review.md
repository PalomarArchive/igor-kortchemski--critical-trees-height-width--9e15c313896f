# Completion audit: unnamed source assertions — 6 November 2026

Reviewer: Claude Sonnet subagent, author of none of the code. No forbidden tokens; all 19
exports depend only on `propext`, `Classical.choice`, `Quot.sound`.

1. Almost-sure longest run (source 1242, group U-e): `Probability.longestRun_ae_tendsto`,
   `longestRun_ae_tendsto_classical` — **PASS** (heads with probability $1-p$, first
   $\lfloor\delta n\rfloor$ flips, normalization $\ln n$).
2. Word multinomial count and example 60 (1188–1192; AD22 (2.1)): `FoataFuchs.card_wordSpace`,
   `card_wordSpace_eq_multinomial`, `card_wordSpace_example`, `card_degreeFiber`,
   `card_degreeFinset` — **PASS**.
3. Condensation (≈319–322): `Cauchy.maxDegree_div_centering`, `secondMaxDegree_div_centering`
   — **PASS**; the "local limit is locally finite" part of the sentence is not covered.
4. Examples 1–2 (338–352, 909–927): `Cauchy.example1_*`, `example2_*` (ℓ⋆, V, $b_n$, $h_n$
   equivalents and existence of laws) — **PASS**; the third family is a separate task (R7).
