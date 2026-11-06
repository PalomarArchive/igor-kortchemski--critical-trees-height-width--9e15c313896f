# Sealing re-audit: `thm:dTVLoc` — 6 November 2026

Reviewer: Claude Sonnet subagent, author of none of the code. **Seal PASS; axioms PASS**
(`docs/source-reviews/dtvloc-axioms-output.txt`, rerun by the reviewer: `propext`,
`Classical.choice`, `Quot.sound`). Diff since `ee66934`: one import and `sorry → exact
thm_dTVLoc μ hμ hε`; `key_prop_W` still a registered hole at that time. No forbidden tokens in
DTVLoc*, LocalBridge*, ExponentialTruncation, QuantileExistence, DeletionDensity*,
ExplorationLaw, MaximalWeakLaw, KolmogorovMaximal, TruncatedMoments, WalkConcentration,
CharacteristicSmall. Spot-checks: `bridge_local_asymptotic` is exactly
$P(S_n=-1)/(n\mu(\lceil b_n\rceil+1))\to1$; `hloc` identical; `deletionDensity` = blueprint (14);
no hidden hypotheses. Issues: LOW only.

Departures from KR19 (route of `docs/references/cauchy-probabilistic-blueprint.md`): no Gnedenko
local limit theorem and no functional Cauchy limit — Fourier concentration, exponential
truncation and one-big-jump counting give Berger's local estimate; an explicit deletion density
with an exact TV bound replaces KR19 Prop. 20's coupling (handles ties and cyclic deletion);
breadth-first case by equality of exploration laws; drift-scale maximal weak law (Kolmogorov)
instead of stable-scale typical sets; explicit quantile existence.
Provers: GPT 6.1 Sol (local estimate, Fourier concentration), Kimi K3.1 Pro (maximal law,
dTVLoc assembly), Claude Sonnet (deletion density, exploration-law equality).
