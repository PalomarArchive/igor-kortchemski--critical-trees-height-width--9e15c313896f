# Formalization report

**Resumed at the user's request on 3 November 2026. See
[HANDOVER.md](HANDOVER.md) for the verified checkpoint, unintegrated edits and
next checks. The formalization is incomplete.**

## Source, scope and evidence

Source: *Critical trees are neither too short nor too fat*, arXiv:2311.06163v2,
`cauchy_revision.tex`, by Louigi Addario-Berry, Serte Donderwinkel and Igor
Kortchemski. SHA-256:
`9ffa32693d3336a8b99ec290e7b607ac61529eaa69e1814d05b5cdf944f2eebc`.
Inventory date: 1 November 2026. The user confirmed this source, correcting the
pasted prompt's `levy_map-final.tex`. See [ROADMAP.md](ROADMAP.md) for execution.

Scope includes all named results and substantive mathematical assertions in
remarks, constructions, examples and prose. Cited assertions remain external
proof obligations requiring exact statement extraction and a verified result;
a citation does not license an axiom. Pure historical descriptions and
bibliographic metadata require no Lean theorem. Open research questions remain
open, while assertions of equivalence and existing examples around them remain
obligations. Scope does not expand to every theorem in every cited reference.

**Update, 6 November 2026 (Claude campaign): `lem:equiv`, `rk:anbn`, `lem:cvproba` and `thm:stochastic_order` are proved, sealed and independently re-audited; later the same day `thm:dTVLoc`, `cor:width` and `thm:heightCauchy0` were also proved, sealed and re-audited; then `prop:W` and `cor:hw`. **All 23 named results are now proved, sealed and independently re-audited**, plus both numbered remarks (`rk:degrees`, `rk:anbn`); full build 4361 jobs, exit 0, no `sorry`; all exports depend only on `propext`, `Classical.choice`, `Quot.sound` (`verification/campaign-axioms-output.txt`). Remaining non-named obligations are listed under "Open obligations after the 6 November campaign" below (route: `docs/references/cauchy-probabilistic-blueprint.md`, audited). New source findings R11–R13 below.**

**The universal and optimality main theorems are proved and independently reviewed:
`Universal.critical_height_width` and `Optimality.critical_short_wide`.
Current completed coverage is 15 of 23 named results, plus the degrees remark.
This is a count of named results, not a fraction of the remaining effort.
The Cauchy main theorems and retained substantive/bypassed source arguments remain open.**
Corrected O01 (uniform LLT), corrected O03 (maximal-degree ratio), full unchanged
O02 (local-deviation ratio), and O04 (sparse critical-law construction) retain their
passing completion reviews. The exact optimality headline and its supporting
fixed-degree height bound have completion PASS in
[optimality-completion-review.txt](docs/source-reviews/optimality-completion-review.txt).
The latest integrated evidence is **4262 build jobs and 494 selected axiom exports**,
all exit0, with only `propext`, `Classical.choice`, and `Quot.sound`.
See the current optimality and Cauchy survival-helper milestones below for
exact evidence and proof departures. The inventory contains **23 named results: 5 theorems,
5 propositions, 10 lemmas, 3 corollaries**, plus **2 numbered remarks**.
The aliases `prop:functional_conv_W` and `prop:W` name one result. The commented
duplicate introduction theorem is excluded.

On 1 November 2026, `lake build` passed with 1766 jobs and no warnings for the
unchanged starter import. Lean is `leanprover/lean4:v4.35.0`; Mathlib is
`v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`; the lockfile records
all dependency revisions. All six skills were previously byte-checked against
`lean-autoformalization-skills`. At that historical setup-only checkpoint, paper-theorem axiom reports and
elaborated-statement reviews did not yet exist; the later milestones supersede
that status. Comparator and clean public-checkout verification remain unclaimed. No full Palomar preflight or registry
action was requested or performed. The eventual deliverable is a local GitHub
candidate with a Palomar-compatible artifact.

## Open obligations after the 6 November campaign

All named results are proved. The declared scope also contains unnamed assertions;
these remain open or only partly covered (no axiom, hole or hypothesis replaces them):

| Group | Assertion | Status |
| --- | --- | --- |
| A07 | Three explicit families (338–358, 909–934): scale equivalents and existence of laws | Examples 1–2 with existence **proved** (`Cauchy.example1_*`, `example2_*`, review `unnamed-items-review.md`); example 3 **proved with corrections** (`Cauchy.example3_*`: corrected ℓ⋆ and V equivalents, `example3_ellStar_not_printed_equivalent`, `example3_scaleIntegral_not_printed_equivalent` refuting the printed ones, height scale, existence); printed polynomial expansion of $h_n$ left unformalized (off by an unbounded factor) |
| A08 | Example orders, e.g. $b_nV(b_n)\sim\frac n\beta\ln(n)^{1-\beta}$ in the third family (969) | **Proved** (`example3_centering_mul_scaleIntegral`, `_isLittleO`); general facts $b_n=o(n)$, $\log b_n\sim\log n$, $h_n/\log n\to\infty$, $b_nV(b_n)=O(n\log n)$ proved |
| A01 | `eq:cvCauchy`: $(S_n+b_n)/a_n\to\mathcal C_1$ in law | **Proved in corrected form** (6 Nov): `Cauchy.cauchy_scalar_limit` (printed centering, limit Laplace transform $e^{\lambda\log\lambda+(\gamma-1)\lambda}$, finding R13) and `cauchy_scalar_limit_correctedCentering` (centering $b_n+(\gamma-1)a_n$, limit $e^{\lambda\log\lambda}$); review `scalar-limit-example3-review.md` PASS |
| A04 | `eq:exp` (KR19 Thm 2, Rk 18): $\ell_\star(b_n)\|v'_n\|\to\mathrm{Exp}(1)$ | Bypassed: only $\|v'_n\|=o_{\mathbb P}(h_n)$ is proved and used |
| B02 | Prose claims around 323–335: condensation (proved: `Cauchy.maxDegree_div_centering`, `secondMaxDegree_div_centering`), local limit of $T_n$, absence of scaling limits, NW07 non-universality, invariance of $h_n$ under the quantile choice | Partly: invariance under quantile choice and both quantile conventions proved (`lem:equiv`, quantile ratios); unique dominant degree proved on a high-probability event inside the height proof; the rest open |
| B01 | Background on other regimes (Brownian/stable scaling, subcritical results, condensation, supercritical tilting) | Open (cited background theories, not formalized) |
| A05–A06, O-a, C01 | Bypassed printed arguments: derivative/exponential survival route (now formalized for `lem:1`, with R14), general BGT Abelian theorem, AD22/composition route for O07 (O05 is now proved as `thm:stochastic_order`; the O06 skew reduction to hub-and-paths sequences and the stars-and-bars height tail on actual trees are proved: `Optimality.eq_or_skewPrecedes_hub`, `degreeHeightCDF_hub_le`, `card_pathSizes_fiber`, `hub_height_tail_ceil`; the source's whole printed proof of `thm:critical_short_trees0` is now formalized as `Optimality.critical_short_wide_printed`, with the $\sqrt f$ reduction and no monotonicity or $f=o(n)$ assumption), real-witness converse | Retained as unproved printed arguments; the corresponding results are proved by alternative routes |
| Q01 | Assertions inside the open-questions section (equivalence of existence formulations; existing examples) | **Proved** (6 Nov): `Optimality.criticalShortWideLimits_iff_probability_orders` (item 1 equivalence); `Cauchy.example1/2_heightWidthProduct_isTheta` ($\Theta_{\mathbb P}(n\ln n)$, item 3) and `example3_heightWidthProduct_isLittleO`; the questions themselves remain open research problems |

**Dependency check (6 November 2026).** None of the open items above is used by any formalized
result. Every result cited inside the paper's proofs is either formalized or replaced by a proof of
exactly the special case used: Fel71/`eq:cvCauchy` (only $|S_{n-1}|/b_n\to1$ is used; maximal weak
law; the corrected limit is also proved), KR19 Thm 21 and Prop 24 (proved), KR19 Thm 2/Rk 18 (only
$\|v'_n\|=o_{\mathbb P}(h_n)$ is used; proved by weak records and a progeny bound), BGT 8.1.6 (only
$\ell_\star\sim\mathbb E[Y\mathbf 1_{Y\ge x}]$ is used; proved), BGT 1.5.9a/b, 1.3.6, 1.3.1, 2.4.7 (the
specific consequences are proved), NW07 (`lem:1`–`lem:3` proved), Ber19 Lemma 4.3 ($b_n\sim n\ell_\star(b_n)$
proved), Jan12 (the paper's own proof formalized), Petrov's lattice LLT and Lemma V.1 (`lem:probtree`
and `lem:local` proved by alternative routes), Foata–Fuchs/[cayley_us] and AD22 Thm 9 (formalized).
The open items are introduction or background assertions not used later (B01, the local-limit,
no-scaling and NW07 non-universality remarks in B02), general forms of cited theorems whose special
cases suffice (Exp(1) hub law, general Abelian theorem), and the printed polynomial expansion of
$h_n$ in the third example, which is false (R7).

Closed during the campaign besides the named results: word multinomial count and
example 60 (`FoataFuchs.card_wordSpace_example`, `card_degreeFinset`), the almost-sure
longest-run law (`Probability.longestRun_ae_tendsto`, U-e), equality of exploration laws
(R11), Le Gall's lexicographic height formula, and the total-progeny generating function.

## Named inventory

Unless updated below, each named-result row has **Lean declaration: none; proof:
not started; paper argument: not formally checked**. Source/planning review is not formal proof.
Labels are the stable identifiers; line numbers refer to the source hash above.

| Label | Statement lines | Required content | Roadmap |
| --- | --- | --- | --- |
| `thm:height_critical0` | 264–271 | Universal height/log size diverges and width/size vanishes in probability on admissible sizes | Proved and reviewed: `Universal.critical_height_width`, both halves on admissible sizes |
| `thm:critical_short_trees0` | 282–289 | For each divergent function, one critical law realizes both strict sharpness limsups | Proved and reviewed: `Optimality.critical_short_wide`; O07 headline via direct parent-path counting |
| `thm:heightCauchy0` | 318–322 | Cauchy height and width equivalents, with arbitrary admissible quantile choices | **Proved and sealed** (6 Nov): `Cauchy.key_thm_heightCauchy`; review `cauchy-main-seal-review.md` |
| `cor:hw` | 324–327 | Cauchy height times width is $O_{\mathbb P}(n\log n)$ | **Proved and sealed** (6 Nov): `Cauchy.key_cor_hw`; review `corhw-propW-seal-review.md` |
| `prop:GWRW` | 550–563 | Both exploration/stopped-walk laws and conditional Vervaat identity | Proved: `CriticalTrees.source_GWRW`; corrected Vervaat indexing, evidence below |
| `rk:degrees` | 572–575 | Degree multiset equals conditioned iid offspring multiset | Proved: `CriticalTrees.Law.degree_multiset_law`; final evidence below |
| `thm:dTVLoc` | 620–627 | Both exploration laws approach artificial-jump excursion in total variation | **Proved and sealed** (6 Nov): `Cauchy.key_thm_dTVLoc`, both explorations; KR19 Thm 21 reproved (local one-big-jump estimate); review `dtvloc-seal-review.md` |
| `prop:functional_conv_W` / `prop:W` | 633–640 | Both extended step processes converge in Skorokhod topology | **Proved and sealed** (6 Nov): `Cauchy.key_prop_W`, both explorations, explicit time change |
| `cor:width` | 644–648 | Width/$b_n$ converges to 1 in probability | **Proved and sealed** (6 Nov): `Cauchy.key_cor_width` |
| `lem:equiv` | 700–706 | $b_n\sim n\mathbb E[Y\mathbf 1_{Y\ge a_n}]$, $h_n\sim V(b_n)$ | **Proved and sealed** (6 Nov): `Cauchy.key_lem_equiv`, both quantile conventions; seal review `cauchy-scale-seal-review.md` |
| `rk:anbn` | 724–727 | Regular variation of scales and $a_n/b_n\to0$ | **Proved and sealed** (6 Nov): `Cauchy.key_rk_anbn`, for every witness $L$ |
| `lem:cvproba` | 739–744 | Survival tails at the two scaled height thresholds | **Proved and sealed** (6 Nov): `Cauchy.key_lem_cvproba`, `_step`; alternative route (R6 bounds + rapid variation) |
| `lem:1` | 819–823 | Uniform survival-step ratio bound | Proved/reviewed: `Cauchy.local_survival_ratio_bound`; separate reviewed finite-height semantics |
| `lem:2` | 845–852 | Integral/inverse bounds for survival sequence | Corrected/proved/reviewed: `Cauchy.local_inverse_survival_bounds`, n≥1; R6 retained |
| `lem:3` | 872–874 | Sublinear logarithm of inverse scale | Proved/reviewed: `Cauchy.local_inverse_log_div_tendsto_zero` |
| `lem:probtree` | 981–985 | Admissible bridge probability is $\exp(-o(n))$ | Proved: `CriticalTrees.Universal.exists_exp_iid_bridge_lower`, `tendsto_log_bridge_div`; alternative proof below |
| `lem:nomasshighdegrees` | 1024–1027 | High-degree vertices carry little conditional total degree | Proved: `CriticalTrees.Universal.no_mass_high_degrees` |
| `prop:width_bound` | 1061–1066 | Exponential maximum-displacement bound for conditioned bridge | Proved: `CriticalTrees.Universal.exists_exp_cond_bridge_maximum` |
| `cor:width_bound` | 1134–1136 | Universal width/$n$ tends to zero | Proved: `CriticalTrees.Universal.tendsto_width_probability_zero`, with corrected deterministic inputs |
| `prop:planetrees` | 1175–1179 | Uniform labelling and forgetting order gives uniform fixed-degree law | Proved: `Law.cond_labeledTreeLaw_degreeEvent`, with positive conditioning event; actual sampling/atoms checked |
| `prop:largedegree` | 1254–1260 | Critical offspring law with large maximal degrees on a subsequence | Proved and reviewed: `Optimality.large_degree_limsup`, `large_degree_subsequence` |
| `thm:stochastic_order` | 1285–1290 | More skewed degree sequences yield stochastically shorter trees | **Proved and sealed** (6 Nov): `Optimality.key_thm_stochastic_order`, AD22 §4 with corrected class multiplicities |
| `lem:large_degree_is_large` | 1314–1317 | Maximal-degree bound via truncated-walk probability ratio | **Proved corrected**, `Optimality.maxDegree_restricted_ratio` and `_real`; completion review `ratio-llt-review.txt` Verdict1 |
| `lem:localLDP` | 1349–1360 | Uniform local probability ratio for all allowed lattice targets | O02 complete, independent PASS; alternative repair of proof gap R5 |
| `lem:local` | 1443–1452 | Uniform lattice LLT | **Proved corrected:** `Optimality.uniform_local_limit`; completion PASS `llt-completion-review.txt`; original false normalization R4 retained |

## Grouped substantive obligations

Groups are source regions to split into exact declarations, not single theorem
claims. Their subclaims and proof displays are detailed in the preserved
[source reviews](docs/source-reviews/cauchy-review.txt) and
[universal/optimality review](docs/source-reviews/universal-optimality-review.txt).
Before completing a group, reconcile all its assertions and cited inputs.

| ID | Source lines | Content retained | Roadmap |
| --- | --- | --- | --- |
| B01 | 293–303 | Asserted Brownian, other stable-index, subcritical scaling/tail/condensation results and supercritical tilting applicability | X01 |
| B02 | 306–335, 583–598 | Cauchy attraction, quantile choice and tail-equivalence invariance, local limits/non-scaling, unconditioned-height nonuniversality | C01–C02, X01 |
| D01 | 376–380 | Neveu objects, finite carrier equivalence, ancestry, root, paths and observables | F01–F04 |
| D02 | 384–425 | DFS/BFS orders and inverses, queue, width bound, cycle lemma, Vervaat fibers | F03, F05 |
| D03 | 543–575 | Product mass, genuine law, stopped walk, conditioning, degree multiset | F04–F05 |
| A01 | 588–598, 691–727 | Stable centering, scale facts, PGF residual, tail equivalent, slow variation, quantile bridges | C01–C02 |
| A02 | 614–651 | Artificial excursion/fallback, vanishing bad event, KR19 sign, extrema/jump mappings, unique large degree | C03–C04 |
| A03 | 656–684 | Iid first-passage forest, marked jump, child forests, ancestor side forests, height sandwich | C05, C10 |
| A04 | 745–800 | Forest maxima, random counts, running minimum, negligible depth, dependence-safe side forests, symmetry, TV transfer | C04, C09–C10 |
| A05 | 803–815 | PGF rearrangements, positivity/monotonicity, survival recurrence, extinction and positive tails | C06 series/positivity/recurrence/finite-height bridge proved/reviewed; regularity, inverse calculus and PGF/reciprocal-scale identities proved/reviewed; slow variation remains open |
| A06 | 819–904 | Derivative/concavity estimate, telescoping integrals, inverse homeomorphism, logarithm and rapid variation, threshold rounding | C06 alternative ratio and C07 actual inverse helpers reviewed; printed derivative route, scale/local-Cauchy bridges and C08 remain open |
| A07 | 338–358, 909–934 | Three explicit families, existence of laws, all scale equivalents, polynomial expansion, endpoint sensitivity | C12; R7 |
| A08 | 936–969 | $b_n=o(n)$, logarithmic equivalents, $h_n/\log n\to\infty$, scale product bound, probability product and example orders | C11–C12 |
| U-a | 986–1019 | Dwass identity, finite lattice witness, binomial mixture, local lower estimates, moving-sample LLN | F05, U01 |
| U-b | 1022–1055 | Maximal degree/$n\to0$, truncation concentration and conditioning transfer | U02 |
| U-c | 1078–1159 | Negative truncated drift, uniform nonpositive mass, both bridge tails, union/absorption, Vervaat range | U03–U04 |
| U-d | 1165–1213 | Labelled spaces, compression, word counts, both Foata–Fuchs inverses and uniform-law transport | U05 |
| U-e | 1220–1243 | Repeat-free paths, conditional sampling bounds, choice order, Bernoulli coupling, full almost-sure longest-run claim | U06–U07, X01 |
| O-a | 1265–1305 | Permutation/order, one-hub majorization, composition convention and tail bound, common subsequence, arbitrary-function reduction | O07 headline proved by alternative route; O05/O06, square-root/sublinear reductions and stronger printed probability assertions remain unproved |
| O-b | 1310–1334 | Restriction positivity, exchangeability, disjoint exceptional increment events, ratio algebra | **Checked:** actual restriction, disjoint exceptional coordinates and factorization; division-free cancellation replaces source ratio argument |
| O-c | 1341–1437 | Recursive supports/deficits, summability, residual mass, mean, admissibility, remainder uniformity, lattice targets and threshold slack | O04 |
| O-d | 1455–1480 | Correct Fourier/Gaussian inversion, variance/third moments, uniform cutoff, high-frequency gap, tails | **Checked via alternative proof:** exact Fourier/Gaussian inversion, moments, full-interval quadratic contraction and weighted tails; Petrov/cutoff argument remains bypassed |
| O-e | 1486–1547 | Laurent polynomial, tilt existence/continuity, rate derivative, variance, measure change, small/large lattice gaps | O02 |
| Q01 | 1554–1559 | Four open directions; item 1's equivalence and item 3's existing examples remain assertions | X01 |

Q01 does not ask the formalization to solve open research problems. The universal
height-width product bound is conjectural; the claimed equivalence of existence
formulations requires a quantifier-preserving proof or an explicit pending entry.
Vague background statements need exact reconstruction before declaring coverage.

## Source findings and correction gates

These began as source-level mathematical findings. R1 and R10 now also have
kernel-checked finite counterexamples as recorded below. The manuscript is
unchanged. Record each original claim and its corrected
variant or unresolved status; a correction is not an author-approved paper edit.
The detailed reviews preserve examples, calculations and proposed repairs.

**R1 — exploration/width (384–425, 1147–1151).** Confirmed missing queue offset:
$Q_i=W_i+1$. Singleton width is 1 but max $W$ is 0; a star has width $k$ but max
$W=k-1$. The upper bound needs 1. The bridge $(0,-1)$ refutes the displayed
Vervaat maximum equals range identity; the upper inequality suffices. The printed
Vervaat increment index also appears one step early under the ordinary convention;
use a precise zero-based rotation and prove it. Include the terminal path value
and prefix case in lexicographic order.

**R2 — probability domains.** The critical law $\delta_1$ has no finite admissible
sizes and its finite product weights do not sum to 1. Preserve it explicitly in
the main theorem's admissibility convention. Never identify ordered DFS degrees
with an iid bridge vector; use multisets or uniform labels. The maximal-degree
ratio requires positive denominator: for $\mu_0=\mu_1=1/2$, $N=1$, $n=3$, its
left side is 1 and denominator 0. First prove a cross-multiplied inequality,
then divide on the positive domain supplied by the application.

**R3 — forest transfer (665–797).** Distinguish the artificial-jump vertex from
the maximum-degree selector until their equality holds on a proved good event.
The height upper bound misses the attachment edge; a root-star refutes it.
At 772 the centered normalization has a nondegenerate stable limit, not convergence
in probability to 1; tightness and $a_n/b_n\to0$ give the needed drift-scale
convergence. A dependent random forest block cannot be replaced in law by the
first block merely from its length. Bound it by the whole first $2b_n$ forest
on a high-probability running-minimum event. Exact artificial-tree mirror symmetry
is unproved; use genuine BGW symmetry and TV contraction or establish it directly.

**R4 — local LLT (1443–1481), confirmed false printed normalization.** For $X$
uniform on $\{-1,0\}$ at its central lattice point and even $n$, the printed left
term tends to $\sqrt{2/\pi}$ while its Gaussian term is 1. A corrected target is

$$
\sup_{k\in\mathbb Z}\left|
\sigma\sqrt n\,\mathbb P(S_n=k)
-\frac{1}{\sqrt{2\pi}}
\exp\left(-\frac{(k-nm)^2}{2\sigma^2n}\right)
\right|\le\frac{C}{\sqrt n},
$$

where $m=\mathbb E[X]$, uniformly under the given moment/adjacent-atom bounds.
Both the variance factor and Gaussian constant matter. The cutoff implication
at 1468 is reversed; choose a valid uniform small positive multiple of $\sqrt n$.
Correct the Fourier Jacobian, Gaussian tail and integer-index residual sum.

**R5 — local large deviations (1490–1547), printed proof gap.** The full,
unchanged lemma is now proved as `Optimality.local_deviation_ratio`, with a
positive-denominator companion and independent completion PASS. The printed
constant-times-$q^d$ absorption fails when the positive integer gap $d$ stays $1$.
The formal proof uses two regimes: large gaps absorb the coarse constant;
bounded gaps use the same midpoint tilt in both probabilities, so variance
cancels and a uniform ratio tends to $1$. Explicit finite upper tilts and
exponential minimization avoid the max-support limit, inverse continuity and
rate differentiation. The source's incorrect monotonicity in extra unary mass
and its Laurent-polynomial/prose defects remain recorded; these bypassed
arguments are not certified or removed from the retained obligations.

**R6 — survival inverses (819–902), proof repairs.** Extend the step estimate to
index zero before summing; restrict strict `lem:2` to positive indices. A decreasing
function's left-endpoint sum is bounded by initial term plus integral, not the
integral alone as at 866. Absorb this endpoint into the constant. For
$F=V_\star^{-1}$, $g=-\log F$, use
$F(m+Cg(m))<Q_m<F(m)$, $g(m)=o(m)$, and rapid variation with rounded thresholds.
This replaces the reversed epsilon comparisons and malformed display at 889–900.
Establish inverse existence/regularity and treat $\varepsilon\ge1$ separately.

**R7 — third example (352, 928–933), substantive mismatch.** For $u=\log x$, the
printed $L(e^u)\sim((1-\beta)/\beta)u^{-\beta}e^{-u^\beta}$ yields

$$
\ell_\star(e^u)\sim
\frac{1-\beta}{\beta^2}u^{1-2\beta}e^{-u^\beta},
\qquad
V(e^u)\sim\frac{\beta}{1-\beta}u^\beta e^{u^\beta}.
$$

At $\beta=1/2$, this gives $2e^{-\sqrt u}$ and $\sqrt u\,e^{\sqrt u}$,
respectively. The latter differs by an unbounded factor from the stated
$e^{\sqrt u}$. Retain the original family and unresolved height expansion;
record a corrected input or output before its implementation. The final product
equivalent may survive, so not every claim in the example is thereby refuted.

**R8 — optimality conventions (1294–1437).** The positive composition's first
part is root-to-hub edge length plus 1; that edge length can be zero. Apply
width at least maximal degree to the original tree. The actual subprobability
invariant is $\sum_i(n_i-1)p_i=0$, hence first moment equals total mass, contrary
to the prose at 1346; adding residual mass at 1 produces mean 1. Retain strict
threshold slack, eventual positivity of $f$, and defined recursion indices.

**R9 — analytic precision (310–335, 588–710, 924, 963).** Local tail formulas
apply to positive indices. Distinguish real/integer and $X$/$Y$ quantiles; the
exact shift by 2 presupposes an integer threshold. Prove the needed asymptotic
bridges. An infimum quantile need not attain its tail inequality at a lattice
jump. The second example states an equality where only equivalence follows.
Use decreasing PGF-derived $\ell_\star$ for the product bound; arbitrary slow
variation alone does not give the asserted bounded ratio. Broad non-scaling and
supercritical-tilting claims need precise topology and feasibility assumptions.

**R10 — Foata–Fuchs singleton (1183–1213).** For the size-one degree vector
$(0)$, the number of nonzero entries is $m=0$. The printed assertion
$1\le m\le n-1$ and the nonempty-word root construction therefore require
$n\ge2$. Keep the singleton as a separate valid labelled tree; do not exclude
it from `prop:planetrees`. Empty size has no rooted labelled tree. The early
labelled-carrier review records this boundary correction.
`CriticalTrees.source_compressed_positive_count_fails` now kernel-proves this
failure on the actual valid labelled singleton degree sequence.

**R11 — breadth-first case of KR19 Prop. 24 (633–648).** KR19 proves the
functional limit only for the lexicographic path; the source cites it for both
explorations and uses the breadth-first case for `cor:width`. Resolved: the two
exploration paths have the same law under the size-conditioned measure
(`Cauchy.sizeLaw_dfsPath_eq_bfsPath`, proved 6 November 2026).

**R12 — queue offset again (≈401, ≈1147) and `eq:boundH` (≈747).** The printed
width bound misses the queue offset $+1$ (see R1; `source_width_bound_fails`), and
`eq:boundH` misses the attachment edge $+1$ (root-star). Both are harmless
asymptotically; the formal route uses the corrected bounds.

**R13 — scalar Cauchy normalization (589–600, ≈778).** With the printed truncated
centering, $(S_n+b_n)/a_n$ converges to $\mathcal C_1+1-\gamma$, not $\mathcal C_1$
($\gamma$ Euler's constant); and "$(S_{n-1}+b_n)/a_n\to1$ in probability" is false
(the limit is non-degenerate). Only $|S_{n-1}|/b_n\to1$ is needed, proved by a
maximal weak law. Found by the Astra research worker, confirmed by an Opus audit
(`docs/references/cauchy-blueprint-audit.md`); not yet formalized.

**R14 — strict log-derivative bound (≈827).** The printed $\ell'(s)/\ell(s)<1/s$ is not strict in
general: for $\mu=\frac12\delta_0+\frac12\delta_2$, $\ell(s)=s/2$ and equality holds. The non-strict
bound suffices; the printed derivative proof of `lem:1` is formalized with it
(`Cauchy.exists_survival_ratio_bound_derivativeRoute`, 6 November 2026).

## External inputs and reuse

The [library/publication survey](docs/source-reviews/library-publication-survey.txt)
records candidate declarations and current artifact constraints. Their selected
closure has not been rebuilt or axiom-audited here. BGW has untracked additions,
so its current commit alone does not preserve the surveyed code. The planning milestone copied no proof code; the implementation milestone below
now records the adopted dependency closure and its actual checks.

Required exact inputs include LG05/cycle coding; Petrov lattice LLT/CF estimates;
Foata–Fuchs and AD22 uniformity/stochastic order; Feller index-one centering;
KR19 Theorem 21, Proposition 24, Theorem 2 and Remark 18; BGT89 Abelian, integrated
slow variation, inverse and quantile results; and Berger (`Ber19`) Lemma 4.3,
$b_n\sim n\ell_\star(b_n)$. The latter does not follow just by substituting
$b_n$ for $a_n$ in an arbitrary slowly varying function. NW07 estimates have
proofs in the paper; formalize corrected versions of those proofs. Background
inputs B01/B02 remain pending exact statement extraction, not silently excluded.

## Review record and future evidence

Initial source-first reviews on 1 November 2026: `/root/cauchy_inventory` for
§§2–3 and related introduction; `/root/universal_inventory` for §§4–6 and the
other introductory results; `/root/library_publication` for candidate code and
live official requirements. Their reports are preserved under `docs/source-reviews/`.
`/root` checked the comment-stripped counts, source hash, key counterexamples
and assembled this inventory and roadmap. These are agent reviews, not human
peer review or Lean certification.

`/root/roadmap_audit` independently reconciled the assembled documents with
the source. The [bounded planning audit](docs/source-reviews/roadmap-audit.txt)
passed after clarifying the BFS prerequisite, separating finite conditioning
from the actual BGW-law bridge, separating deterministic forest coding from
maximal-vertex identification, and making the Berger scale input explicit.
It confirmed all 23 named results and both remarks, found no remaining package
cycle or major omitted reviewed prose region, and independently checked the
queue, LLT and third-example counterexamples. This is not a passing review of
elaborated Lean statements, full exact-declaration coverage, proofs or publication
compatibility. The first three proposed task contracts are mathematically sound;
their Lean elaboration and implementation remain pending.

At each milestone add exact exports, actual build/axiom evidence, reviewer and
scope/date, and whether the paper proof was followed, corrected, partly bypassed
or replaced. No elaborated main statement has yet passed fidelity review.
Reconcile the full inventory on source/scope changes and before completion.
The implementation milestone below supersedes the initial F01 starting point.


## Historical implementation and review checkpoints

The entries below preserve the evidence and status at each earlier checkpoint.
Their words “current”, “next”, and “open”, and their job/export/coverage counts,
refer to that checkpoint only. The current summary above and the optimality
completion milestone below supersede those operational statements. Earlier
passing reviews remain reusable for unchanged definitions and dependencies.

### Implementation milestone: finite geometry and genuine law

The user authorized execution of the full roadmap after the planning milestone.
The mathematical source and its inventory are unchanged. Current implementation
uses the `CriticalTrees` namespace and a Mathlib-only dependency declaration;
it has not added an assumed branching law or custom axiom.

- F01: `Tree/Basic.lean`, `Vertices.lean`, `Finite.lean`, `Fringe.lean` give the
  finite carrier, root/children/lookup, duplicate-free address enumeration,
  positive size, finite size classes, and exact prefix/child address relations.
- F02: `Tree/Geometry.lean` proves root-depth-zero height, finite generation/width
  semantics, `height_lt_size`, `generationSize_eq_zero_of_height_lt`,
  `one_le_width`, `width_le_size`, and `maxDegree_le_width` by injecting children
  into their actual common generation. No BFS inequality is assumed.
- `Tree/LocallyFinite.lean` and `LocallyFinite/Neveu.lean` prove positive-address
  transport, finite/canonical reconstruction, `equivFiniteVertices`, and the
  Neveu root/prefix/consecutive-child axioms. A separately packaged equivalence
  with a raw subset structure is not advertised.
- `Tree/DFS.lean`, `Decode.lean`, `Excursion.lean`, `CycleLemma.lean` prove DFS
  coding/inverse, skip-free excursion properties, unique good cyclic rotation,
  and weighted cycle enumeration. The inverse uniform-shift law is constructed
  in `LocallyFinite/BridgeLaw.lean`; the complete first-minimum Vervaat and BFS
  probability laws remain separate obligations.
- The adapted `LocallyFinite` modules construct the iid offspring/pruned
  Bienaymé law, prove its finite atoms, guarded size conditioning, generation
  laws, extinction and finite-mass normalization for mean at most one and
  non-unary law. `Law/Conditioned.lean` supplies the public PMF product-weight
  size law, its exact atoms and full `map_sizeLaw` equality with the constructed
  conditional measure. Zero-mass sizes give a zero measure, never an arbitrary tree.
- `Law/Admissible.lean` proves explicit comb-tree masses and arbitrarily large
  admissible sizes when the offspring law has positive atoms at zero and at a
  positive integer, including periodic laws. Deduction of these support
  conditions from the general nondegenerate critical hypotheses remains pending.
- `Probability/ForestMax.lean` constructs actual iid finite samples with a PMF,
  proves all-below mass, complement/union/exponential bounds and scalar limits.
  `Probability/ConditioningBounds.lean` proves the exponential/subexponential
  conditioning transfer along a restricted filter, including changing sample
  spaces. These helpers do not prove the missing source tail estimates or
  identify a conditioned-tree event by assumption.

Exact originals of adopted BGW code and forest proof patterns are recorded by
content hash in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md), with Apache-2.0
text preserved. The source checkout is untouched. The selected constructed-law
closure was recompiled here; this is no longer merely candidate-reuse evidence.

Independent finite-interface review passed before dependent geometry work;
[tree-interface-review.txt](docs/source-reviews/tree-interface-review.txt)
records its boundaries. The later
[law-geometry-review.txt](docs/source-reviews/law-geometry-review.txt)
passes the constructed-law, guarded-condition and geometry semantics, without
claiming BFS, first-minimum Vervaat or the entire stopped-walk proposition.
Mechanical checks and subsequent results are recorded at the next integration.


### Further integration: BFS, degree law and admissibility

- F03 is implemented in `Tree/BreadthFirst.lean`: actual FIFO traversal,
  generation-frontier boundary invariant, preterminal nonnegative walk,
  degree-minus-one recurrence, and corrected width sandwich
  `maxDegree_le_width_le_breadthFirst`. `source_width_bound_fails` kernel-proves
  that the printed inequality without the queue offset fails on the singleton.
  [Independent integration review](docs/source-reviews/bfs-integration-review.txt)
  passed for these statements and their definitions.
- `Tree/BreadthFirstDecode.lean` proves both reverse-parser identities, BFS code
  injectivity, existence on every excursion word and the unique BFS-tree
  correspondence. BFS probability-law transport is still separate work.
- `Law/CriticalSupport.lean` deduces positive zero/higher atoms from criticality
  and non-unarity, making the admissible filter nontrivial. For the deterministic
  unary law, every finite size mass is zero and the filter is explicitly bottom.
  The former support-to-cofinality gap is now closed.
- `Law/DegreeMultiset.lean`, export `CriticalTrees.Law.degree_multiset_law`, proves
  the complete claim `rk:degrees` for every offspring PMF and size, generalized
  canonically to zero-mass sizes. A pre-proof independent review checked the exact
  elaborated type. The proof follows the paper's cycle/multiset-invariance route
  via the constructed inverse uniform-shift law; no assertion of ordered iid
  DFS degrees is used. Final source/axiom evidence is recorded next.
- `LocallyFinite/ExcursionLaw.lean` supplies the exact conditional iid excursion
  law for DFS codes. `prop:GWRW` is still partial: first-minimum Vervaat
  pushforward, BFS probability transport and the full stopped-path formulation
  remain obligations.

Next main work is F05: finish BFS code weight/law transport and the exact
Vervaat pushforward, then U01's subexponential size-mass estimate. The universal,
optimality and Cauchy main theorems are all still open. No proof of `lem:probtree`
is inferred from the conditional probability helpers.


### Current proof evidence

The integrated default build passed with 3162 jobs, including the BFS weight
module. The checked public
exports, including `Law.degree_multiset_law`, the exact conditioned-law
pushforward, critical/unary admissibility, corrected BFS width bound and BFS
excursion bijection, have only `propext`, `Classical.choice`, and `Quot.sound`
in their reported axiom closures. The reproducible probe and actual output are
[verification/Axioms.lean](verification/Axioms.lean) and
[verification/axioms-output.txt](verification/axioms-output.txt). Newly added
exports must be checked after their own builds; an earlier output is not evidence
for a later source change. No publication/Comparator verification is claimed.

`rk:degrees` is complete as a named mathematical claim, not merely a conditional
helper. The exact pre-proof statement review is in the law/geometry record;
an [independent completion review](docs/source-reviews/degree-law-completion-review.txt)
by `/root/forest_helpers` confirmed its source fidelity and cycle/multiset proof
correspondence. The temporary type-only
probe was removed after the actual theorem was integrated. Every universal,
optimality and Cauchy main result remains open.

The ongoing task is active. The exact BFS conditional excursion law is now integrated. Next work is
the endpoint-inclusive first-minimum Vervaat pushforward/full stopped-walk
formulation of `prop:GWRW`, followed by U01. The rest of the inventory and all
source-correction gates remain binding; no milestone is whole-paper completion.


### F05 conditional exploration update

`LocallyFinite/BreadthFirstLaw.lean` now proves the BFS conditional excursion
atom and arbitrary-event laws, using the actual FIFO bijection and product
weights. It also proves equality of the DFS/BFS conditioned count-vector laws.
The integrated build passed with 3162 jobs and no warnings. The cyclic
first-minimum transform in `Walk/Vervaat.lean` is constructed from the proved
cycle lemma and has a proved first-minimum characterization, increment-multiset
invariance and weight preservation. Exact endpoint-inclusive indexing and
its probabilistic pushforward are the next tasks. The complete stopped iid
path formulation is still not claimed; `prop:GWRW` remains partial.


### F05 and U01: exploration laws and subexponential bridges

The current integrated default `lake build` passes with 3428 jobs and no
warnings. `verification/Axioms.lean` and its current saved output check 51
selected public exports; every reported closure contains only `propext`,
`Classical.choice` and `Quot.sound`. These include the new source-facing results
and their finite-variance local-limit dependency. This is build/axiom evidence,
not independent kernel replay, Comparator evidence or full Palomar preflight.

`CriticalTrees.source_GWRW` proves the complete mathematical content of
`prop:GWRW`: actual infinite iid offspring samples, the first positive hit of
-1, both endpoint-inclusive DFS and genuine FIFO BFS cumulative paths, and the
conditional Vervaat identity on that same infinite sample space given the
hitting time. `Walk/ConditionalPrefix.lean` proves the actual finite-prefix
marginal and conditional transport. `Walk/VervaatEndpoint.lean` characterizes
the earliest global prefix minimum including the terminal value; rotation
starts with the increment after that minimum. This explicitly corrects the
source indexing ambiguity. `Walk/VervaatLaw.lean` proves the arbitrary-event
pushforward, and `Law/Exploration.lean` identifies it with the public conditioned
finite-tree law in both orders. No ordered iid-tree-degree assertion is used.
The source cycle/Vervaat strategy and all probability identifications used in
this proposition were checked; the independent completion review is
[the GWRW review](docs/source-reviews/gwrw-completion-review.txt).

`Universal/Subexponential.lean` proves `lem:probtree` under criticality alone:
for every positive epsilon, every sufficiently large positive bridge mass is
at least exp(-epsilon*n). The exact scalar convolution law is identified with
the finite iid count-product bridge event. `tendsto_log_bridge_div` proves
log(p_n)/n tends to zero along the exact admissible-size filter; the generic
`Probability/Subexponential.lean` proves equivalence with the exponential-rate
form and supplies the concrete nonnegative sublinear rate -log(p_n). The unary
law has no positive bridge sizes and is handled explicitly.

This is a substantive alternative proof. `Law/CriticalTruncation.lean` retains
positive atoms through a cutoff, replaces the leaf mass to make total mass and
first moment equal to the same retained scale, and normalizes to a genuine
finite-support critical law. It proves pointwise scaled domination, actual L2
integrability, full support and scale convergence. `Law/FiniteSpan.lean` proves
a finite cutoff preserves the full integer lattice span. The actual Gaussian
attraction and local limit theorem then give a lower bound for the truncated
law at every sufficiently large compatible size. Product domination transfers
it to the original law. No variance or stable-domain hypothesis is added to
the original law. The selected Apache-2.0 scalar proof closure and additional
forest lower-bound proof pattern have content-hash provenance in
`THIRD_PARTY_NOTICES.md`. Independent statement and completion reviews are
[the U01 statement review](docs/source-reviews/subexponential-statement-review.txt)
and [the U01 completion review](docs/source-reviews/subexponential-completion-review.txt).

Within U-a, the exact multiplied Dwass identity and finite lattice witness are
now proved. The source binomial-mixture construction, the near-linear local
bound `eq:A`, and the moving-sample LLN `eq:Aprime` have been bypassed and remain
separate substantive obligations. This proof does not certify those arguments.
Within U-c, `Walk/Bounds.lean` proves the required Vervaat maximum upper bound
by the original range (and the two-sided absolute-prefix version). It does not
certify the false printed equality. The queue offset correction remains in
force. All other inventory rows and grouped obligations retain their stated
pending status; the whole paper is not yet formalized.


### U02–U04: high-degree mass, bridge maxima and universal width

The integrated default build now passes with 3440 jobs and no warnings.
The current saved axiom probe checks 63 selected public exports; all closures
use only the three permitted axioms. The exact statements passed early
independent review before main proof implementation, including the positive
cutoff in U02. The [completion review](docs/source-reviews/universal-width-completion-review.txt)
checks current source hashes, actual normalization/conditioning, strict queue
slack, source correspondence and the current build/axiom evidence. It also
independently read the saved output. This supersedes the preceding 51-export
milestone as the current integrated evidence.

`Universal/HighDegrees.lean` proves `no_mass_high_degrees`, the exact
`lem:nomasshighdegrees` statement with a positive cutoff and probability
strictly greater than 1-epsilon along admissible sizes. It also proves the
stronger form with one cutoff independent of the final probability error and
vanishing bad-event probability. `Universal/Truncation.lean` identifies bounded
offspring means with actual finite first-moment sums. The proof uses genuine
finite-product Hoeffding concentration for the bounded aggregate, the exact
bridge intersection, the proved subexponential denominator and the actual
degree-multiset law. Taking the complement uses probability normalization only
at admissible sizes. This replaces the source finite-atom binomial decomposition;
the individual binomial-count bounds and that decomposition are retained as
bypassed substantive obligations in U-b.

`Universal/BridgeMaximum.lean` proves `exists_exp_cond_bridge_maximum`, source
`prop:width_bound`, for every critical offspring law. The maximum event includes
both endpoints of the actual integer prefix walk. On a bridge, a large negative
prefix forces a lower deviation of bounded offspring sums on that prefix;
a large positive prefix forces one on the complementary coordinates. Uniform
concentration over arbitrary coordinate subsets, the two-sided finite union,
exponential prefactor absorption and the subexponential denominator give the
source exponential conditional bound. The law need not have finite variance,
bounded support or nonperiodic support. Null conditioning uses the canonical
zero measure. No exponential upper-tail bound is asserted for unbounded
unconditioned offspring.

This U03 proof replaces the source truncated-increment negative-drift,
uniform-positive-mass and Markov comparison steps. Those precise intermediate
source assertions remain obligations in U-c. Its use of the endpoint intersection,
independence of actual product coordinates, union bound and conditioning ratio
has been formally checked. `Probability/IIDConcentration.lean` derives its
sub-Gaussian bounds from bounded observables and genuine iid marginals and
independence; it takes no concentration conclusion as an assumption.

`Universal/Width.lean` proves `exists_exp_width_bound` and
`tendsto_width_probability_zero`, hence `cor:width_bound` and the width half of
`thm:height_critical0`. It transports the actual BFS code law through the Vervaat
map and bounds transformed prefixes by twice the original absolute-prefix
bound. The corrected queue estimate includes one; strict slack
1 < (epsilon/2)*n is proved for large sizes before using it. The false printed
queue inequality and exact range equality are not used or certified.
`Law/SizeSupport.lean` proves event transport on the actual conditioned size
fiber, including all canonical zero cases. The prose consequence that maximum
degree is sublinear in probability is proved by
`tendsto_maxDegree_probability_zero`, using the deterministic maximum-degree
bound by width. This is a different deduction from the source high-degree-mass
argument and leaves that stronger mass lemma independently proved.

The full height assertion remains open. U05 needs a genuine rooted labelled
nonplane carrier, the plane-forgetting degree-fiber count, Foata–Fuchs inverses
and uniform-word transport. No named optimality or Cauchy result is complete.
All unlisted inventory entries and source correction obligations retain their
pending status. No publication, Comparator or full Palomar check is claimed.


### U05 foundations and concrete independent blocks

The current integrated default build passes with 3450 jobs and no warnings.
The saved current axiom probe checks 86 public exports; each closure uses only
`propext`, `Classical.choice` and `Quot.sound`. This includes the new actual
forget-order map, ordered-child recursion, concrete logarithmic-block rate,
finite conditional-uniformity helper and finite counterexamples. The exact
probes are outside the library closure; completed temporary statement probes
were removed after the actual source-facing theorems and review records were
integrated. No source or scope change occurred; the original full inventory
continues to apply.

`Universal/TreeSize.lean` now discharges the actual tree-size consequence in
U-a. It proves the exact real Dwass factor, log sizeMass divided by size tends
to zero, every-exponential eventual lower bounds for actual size-event masses,
and exponential rarity transfer under both the constructed conditioned law
and public finite sizeLaw. The transfer is a theorem with an explicit rarity
premise, as in the source; it does not claim a new unconditional event estimate.
Its correspondence review is appended to the existing U01 completion review.
The source mixture, eq:A and eq:Aprime are still separate pending assertions.

U05 has genuine finite carriers and semantic bridges:

- `Tree/Labeled.lean` defines finite rooted labelled nonplane trees by a fixed
  root and parent map with every vertex reaching that root. It proves the
  first-hit depth recurrence, no nonroot cycles, depth and height below size,
  correct offspring-degree sum, singleton/empty cases and permutation relabelling
  preserving degrees, depth and height. The root self-parent value is excluded
  from offspring counts.
- `Tree/VertexParent.lean` identifies actual plane-tree vertex occurrences with
  Fin size, proves the address dropLast parent has first root-hitting time equal
  to address length, and proves that bijective labellings correspond to the
  actual size-factorial permutations. Repeated equal fringe shapes stay distinct.
- `Tree/LabeledPlane.lean` constructs the unique actual forget-order tree from
  an actual plane tree with a bijective vertex labelling. It proves the exact
  child-address fibre, parent intertwining, address-depth, degree and height
  identities. This is the semantic map required by the random-labelling step;
  it is not yet the conditional uniform-law proposition.
- `Tree/ChildOrder.lean` orders each genuine parent fibre and constructs the
  finite plane subtrees by well-founded recursion, with unique recursive
  solution. It counts the local child-order choices by the product of degree
  factorials. This does not count the actual plane-forgetting fibre until its
  full labelled reconstruction equivalence is proved. The root shape by itself
  can identify different orderings of equal-shaped siblings, so labels must be
  reconstructed explicitly.

The independent reviews are in
[labeled-tree-interface-review.txt](docs/source-reviews/labeled-tree-interface-review.txt),
[labeled-plane-interface-review.txt](docs/source-reviews/labeled-plane-interface-review.txt)
and [child-order-interface-review.txt](docs/source-reviews/child-order-interface-review.txt).
The exact full fibre target and stable degree compression have passed early
source review; their implementation remains in progress. All conditioning in
future prop:planetrees must have positive degree-event mass before being equated
to a nonzero uniform distribution. No Foata–Fuchs or conditional-uniform-law
completion is inferred from these foundations.

`Probability/BernoulliBlocks.lean` proves exact product probabilities for
independent all-head blocks, explicit consecutive-run witnesses in the flattened
array and exponential no-run bounds. `Probability/LogarithmicBlocks.lean`
discharges the numerical rate for the concrete choices ceil(M log n) and
floor(delta*n) divided by that block length, under an explicit head-probability
margin. Thus the literal no-run probability in that actual finite product tends
to zero. Source U06 still requires the dependent good-index coupling and its
sampling bounds, the link to the required coin prefix, and the full almost-sure
longest-run assertion. These independent-block helpers alone prove none of those.
`Probability/UniformFiber.lean` proves the generic constant-atom conditional
uniformity theorem. The actual tree atom/count premise remains an A3/A4 obligation.

`Examples/SourceCorrections.lean` now kernel-proves that the actual bridge
(0,-1) has Vervaat maximum 0 and bridge range 1, refuting the printed exact
range equality. It also proves that the valid labelled singleton has zero
positive-degree entries, refuting the unguarded m>=1 claim. Together with the
existing singleton queue counterexample and valid range upper bounds, these
make the R1 and R10 corrections explicit proof artifacts. The manuscript remains
unchanged. Every unresolved named main result and grouped source assertion
retains its status; this is not whole-paper or publication completion.

### 3 November 2026: actual plane fibres and stable compression

The default `lake build` passed with **3455 jobs and no warnings**; actual output
is `verification/build-output.txt`. The refreshed
`lake env lean verification/Axioms.lean` exited 0 and checked **100 selected
exports**, all with only `propext`, `Classical.choice`, and `Quot.sound`.
Three further compression axiom checks and elaborated completion types are in
`docs/source-reviews/u05-completion-types-output.txt`. This supersedes the
86-export checkpoint. The scoped independent
[completion review](docs/source-reviews/u05-fiber-word-review.txt) passed after
reading the current proofs, actual outputs and relevant source. The reviewer
was Claude Code `claude-sonnet-5-5` at High effort under the existing project
external-review authorization; the raw result is retained. This is not an
independent kernel replay, Comparator or full Palomar check.

`Tree/PlaneRealization.lean` now constructs the actual bijective vertex
labelling of a prescribed family of child orders and proves `forget_realize`.
`Tree/PlaneFiber.lean` recovers the actual orders from a labelled plane tree,
proves both inverses, and exports `LabeledTree.planeFiberEquiv` and
`LabeledTree.card_planeFiber`. The fibre is exactly the set of labelled plane
trees forgetting to the given labelled parent tree; its cardinality is the
product of factorial offspring degrees. Equal-shaped siblings remain distinct
through their labels. `Tree/VertexExt.lean` supports the reconstruction.

`Tree/Compression.lean` proves the unique stable old-to-new permutation, both
class ranges and within-class orders, transported degree validity, the concrete
height-preserving degree-fibre relabelling equivalence, and the corrected
singleton/nontrivial-size bounds. This resolves the deterministic compression
part of U-d and the corrected R10 count bounds. Uniform-measure transport is
still a separate obligation. `Tree/VertexWeight.lean` identifies the actual
plane weight with the product indexed by labels and forgotten-tree degrees.

The actual sampling definitions in `Law/Labeling.lean` and all five proposed
A4–A6 targets passed [early independent review](docs/source-reviews/labeling-interface-review.txt).
They draw a genuine size-conditioned plane tree, uniformly label its distinct
vertex occurrences, and push forward by the actual forget map. The reviewed
conditional-uniformity target includes positive degree-event mass. The proof
file `Law/LabelingLaw.lean` is still being repaired and is outside the default
import closure; **prop:planetrees is not yet complete**.

The same scoped reviewer passed the new Foata–Fuchs finite-word interface:
exact multiplicities, global-prefix repeats, support count and repeat count,
including the singleton empty word. The actual types were checked separately;
word proofs, decoder/encoder, both inverses, uniform word law and the height
argument remain pending. The numerical multinomial example stays in scope even
though it is not part of this initial word-interface task. No remaining paper
obligation is removed by either review.

### 3 November 2026: actual random labelling and prop:planetrees

`Law/LabelingLaw.lean` is now integrated. The default build passed **3458 jobs
without warnings**, and the refreshed batched axiom probe exited 0 for **106
selected exports**, all using only the permitted three axioms. Actual build and
axiom output remain in `verification/`. The elaborated five completion types
and two extra zero-numerator axiom checks are retained in
`docs/source-reviews/labeling-completion-types-output.txt`. The independent
[completion review](docs/source-reviews/labeling-completion-review.txt), Verdict1,
passed after reading the actual source, implementation and evidence.

The source proposition is exported as `Law.cond_labeledTreeLaw_degreeEvent`.
It conditions the actual sampled labelled tree on a positive-probability exact
degree-vector event and identifies its whole measure with the uniform measure
on that finite degree fibre. The finite all-size atom formulas and actual
plane-tree marginal are proved, including singleton and zero-size-mass cases.
The factorial count and constant atom premise are discharged by actual proofs,
not assumed. Explicit lemmas show that the numerators vanish at inadmissible
sizes; no false zero-denominator cancellation is used. There is no added
criticality or variance assumption. This is one further named source result;
**the universal height theorem remains open**.

`Probability/UniformTransport.lean` supplies a proved generic injective-map
transport of finite uniform laws. The three tree-specific compression-law and
graph-coupling targets passed early independent review (Verdict2 of the same
record), but their implementation is still outside the integrated milestone.
`Law/LabelingHeight.lean` separately passed a focused build for the actual
height pushforward and arbitrary height events; it awaits the next integrated
evidence/review milestone. Ordered labelled degree-vector exchangeability and
its conditioned iid identification remain separate obligations.


### 3 November 2026: finite words and compression law integration

The default build passed **3462 jobs without warnings**. The refreshed batched
axiom probe checks **122 selected exports**, all with only `propext`,
`Classical.choice`, and `Quot.sound`. Actual outputs remain in `verification/`;
the additional elaborated types are in
`docs/source-reviews/word-compression-completion-types-output.txt`.
Scoped independent completion review **passed** in
`docs/source-reviews/word-decode-review.txt`, Verdict1. This is compiled and
reviewed supporting progress, not a new named-paper completion.

`Tree/FoataFuchs/Word.lean` proves nonemptiness of the exact multiplicity word
space by enumerating the slots `(i,r)` with `r<d_i`, exact support size, and
`repeatCount = n - positiveCount d - 1`. Repeats are global-prefix repeats;
the valid singleton has an empty word and zero repeats. The general multinomial
count and the source's numerical cardinality example remain open.
`Tree/FoataFuchs/Compression.lean` proves invariance of the positive count under
relabelling, validity of the transported degrees, and that the stable transport
satisfies the `IsCompressed` word interface using its own positive count.

`Law/LabelingHeight.lean` proves the actual labelled-tree height pushforward is
the size-conditioned plane-tree height pushforward, including all sizes and
arbitrary height events. `Law/Compression.lean` proves the exact uniform-law
pushforward under relabelling, both marginals of the explicit graph coupling,
and almost-everywhere equality of heights. Normalization is proved when the
degree fibre is nonempty; nonemptiness for every valid vector is still a decoder
obligation. Specialization to the actual stable permutation gives equality of
height laws. These measure identities do not by themselves finish the source's
probability-coupling existence for every valid vector.

`Tree/FoataFuchs/Decode.lean` is outside the default import closure and contains
only concrete definitions. Its focused build and nine proposed interface types
pass; the independent early review **passed** in
`docs/source-reviews/word-decode-review.txt`, Verdict2. The targets include total
attachment, unique decoding, nonroot coverage, the source path-edge union and
height bounds. No decoder, encoder, inverse or uniform-word-law proof is claimed.
Universal height, optimality and Cauchy results remain open, with all existing
bypassed arguments and source-correction obligations retained.


### 3 November 2026: actual decoder, ordered degrees and full compression coupling

The default build now passes **3475 jobs without warnings**. The current batched
axiom probe checks **144 selected exports**, all with only the permitted three
axioms. `verification/build-output.txt`, `verification/axioms-output.txt`, and
`docs/source-reviews/decoder-degree-completion-types-output.txt` contain the
actual evidence. The scoped completion review **passed** in
`docs/source-reviews/decoder-sampling-review.txt`, Verdict1. The existing
early reviews apply: `word-decode-review.txt` Verdict2 for decoder/height targets
and `labeling-degree-review.txt` for the ordered-law and symmetry targets.

`DecodeTree`, `DecodeAttachments`, `DecodeConstruction`, and `DecodeProperties`
under `Tree/FoataFuchs/` now prove actual attachment totality, injectivity and
coverage of every nonroot, parent reachability, exact offspring degrees and
unique decoding in the degree fibre. Reachability follows by induction on word
positions: a repeat uses an earlier occurrence and a first occurrence uses its
predecessor. The singleton branch uses the genuine unique singleton, without
inventing a first word entry. The actual decoder is chosen only after its
existence is proved. All-size attachment equivalence and the compressed terminal
leaf formula are proved. `Height.lean` proves exact depth increments for global
first-occurrence blocks, the corresponding height bound and the additional
terminal-leaf edge bound. These deterministic consequences still take `Decodes`;
the concrete decoder now supplies that predicate. They do not prove the
probabilistic height theorem.

`Law/LabelingDegree.lean` proves `map_labeledTreeLaw_degree`: the entire ordered
labelled degree vector of the actual sampled tree is iid offspring conditioned
on its sum being one less than the size. This includes inadmissible sizes and
size zero as zero measures. The proof supplies the missing symmetry bridge:
actual relabelling invariance, finite permutation orbits of vectors, constant
atoms on multiset fibres and equality of the already proved multiset laws.
It assumes no Foata–Fuchs count. `Tree/VertexSum` and `Law/LabelingStatistics`
prove the actual additive degree-statistic and multiset transfers. This fills
the ordered-law step used in source line1222; the remark alone stated only the
unordered law. The early review also notes the source's omitted compression
step at line1222; the formalization retains explicit stable compression.

`Law/CompressionCoupling.lean` uses actual word nonemptiness and the proved
decoder to prove every valid degree fibre nonempty. It exports
`compression_probability_coupling`: the actual stable relabelling graph is a
probability coupling, both exact uniform marginals are proved, the target vector
is valid and compressed, and heights agree almost surely. Arbitrary height-event
bounds transfer. The earlier extra nonemptiness premise is now discharged for
every valid vector, including the singleton.

The explicit source `P_i` edge-union correspondence, encoder construction and
both inverse proofs remain open. The concrete encoder definitions and ten
proposed targets compile and passed independent early review in
`docs/source-reviews/foata-encode-review.txt`. The word
multinomial cardinality and numerical example60 have passing early statement
review but remain unproved. Universal height, optimality, Cauchy results and
all retained bypassed paper arguments remain open. This is no whole-paper,
Comparator or Palomar completion claim.


Historical pre-integration note (superseded by the next milestone): the three
sampling-without-replacement/good-index/joint-coupling targets passed
independent early review (`decoder-sampling-review.txt`, Verdict2), with exact
prefix counts, remaining denominators and iid coin marginal kept explicit.
Their proofs remain open. The encoder's root-path endpoints, ancestor closure,
actual edges, nodup and leaf coverage now pass focused gates. `EncodeSuffix`
proves the required deepest-seen source suffix characterization. `EncodeEnumeration`
proves that the fresh-vertex enumeration lists every nonroot exactly once and
that `encodeList` has length `n-1`; the multiplicity proof is being checked.
These encoder additions are outside the 3475-job/144-export checkpoint and await
integration and scoped completion review. Neither inverse is proved yet.

### 3 November 2026: concrete encoder and conditional good-position estimate

The current default build passes **3496 jobs without warnings**, and the batched
axiom evidence covers **171 selected exports**, using only `propext`,
`Classical.choice` and `Quot.sound`. Actual evidence is retained in
`verification/build-output.txt`, `verification/axioms-output.txt` and
`docs/source-reviews/encoder-sampling-types-output.txt`. Scoped independent
completion review passed in `docs/source-reviews/encoder-sampling-review.txt`
(raw JSON retained; exit0, is_error=false, permission_denials=[], exact
claude-sonnet-5-5 High). The unchanged early passes are
`foata-encode-review.txt` and `decoder-sampling-review.txt`, Verdict2.

The concrete source encoder now has proved root paths, deepest-seen suffixes,
fresh-leaf visits and a discovery enumeration containing every nonroot exactly
once. Consequently `encodeList` has length `n-1` and exactly the prescribed
multiplicity of each label. `EncodeConstruction` supplies the actual unique
word satisfying `Encodes`. `EncodeInverse`, `EncodeSegments`, `EncodeDecode`
and `EncodeRepeats` prove its aligned child enumeration, parent equations,
explored-set and word-prefix support invariants, and repeat characterization
at segment boundaries. The filename `EncodeInverse` does not assert that either
inverse has been proved: both inverse identities and the word/tree uniform
transport remain open. The source suffix characterization required by the
early reviewer is now proved.

`PathCuts`, `PathSegments` and `PathEdges` provide the sorted global repeat cuts,
their rank decomposition, and a generic adjacent-edge list characterization.
The actual union of the source paths' edges remains open.

`SamplingPerm`, `SamplingCounts` and `SamplingLaw` prove the actual prefix
conditional law. Position permutations preserve exact multiplicities and the
uniform word measure; permutations of unobserved positions preserve a prefix
fibre. Double-counting word/position incidences gives the exact next-letter
probability `(d i - p.count i)/(n-1-p.length)` after any positive-mass prefix.
This establishes sampling without replacement without presupposing a
multinomial word count or the unfinished tree bijection.

`SamplingGood`, `SamplingBounds` and `GoodEstimate` prove the exact mass of
unseen low-degree labels and the source lower bound
`1 - β/(1-δ) - δ*K/(1-δ)` at every permitted position. The denominator uses
the paper's one-based position `k+1`, so it is at least `(1-δ)*n`. The proof
directly partitions degree mass into unseen low-degree, high-degree and
already-seen low-degree labels; it checks the source's counting argument in
this combined form. Separate high-degree and repeated-low-degree conditional
probability bounds are not exported and remain explicit obligations.

The actual iid coin coupling, probabilistic height assembly, full almost-sure
longest-run assertion, word multinomial count and example60 remain open.
No new named main theorem or whole-paper completion is claimed. All previous
corrections, bypassed arguments, optimality and Cauchy obligations are retained.

### First actual encoder inverse and genuine iid coupling

The integrated default build now passes **3515 jobs**, with **182 selected
axiom exports** using only `propext`, `Classical.choice` and `Quot.sound`.
Scoped independent completion review passed in
`docs/source-reviews/inverse-coupling-review.txt`, Verdict1 (raw Claude JSON
retained; exit0, is_error=false, permission_denials=[], claude-sonnet-5-5 High).
Earlier unchanged passing reviews remain applicable to their dependencies.

`FoataFuchs.decode_encode` and `decode_eq_of_encodes` prove the first actual
inverse: encoding a degree-fibre tree and decoding the resulting word returns
that same tree. Exact segment-position enumeration, global repeat counts and
actual step targets supply the proof. The opposite inverse and uniform
word/tree transport still remain open at this milestone.

`FoataFuchs.exists_goodPosition_coin_coupling` constructs a genuine joint law
with actual uniform word marginal, full iid coin product marginal and
almost-sure head-implies-good support. The proof uses finite thinning weights
and fibrewise product averaging, checking the full product distribution rather
than only coordinate marginals. This is a substantive implementation of the
paper's coupling assertion by an explicit finite joint distribution.

The same independent review passed the exact early statements H1 (finite
short-height bound using L+1 heads for L edges), H2 (vanishing probability below
each fixed positive multiple of log n), and H3 (ratio divergence at every real
threshold on admissible sizes). Actual elaboration evidence is
`docs/source-reviews/height-interface-output.txt`. These are statement passes,
not proofs of universal height. The full almost-sure longest-run assertion,
reverse inverse, uniform transport and final height assembly remain obligations.
No main-result completion count changes at this milestone.

### Actual Foata–Fuchs equivalence and uniform logarithmic estimate

The integrated checkpoint passes **3531 jobs** and **203 selected axiom
exports**, with only the three permitted standard axioms. The complete stdout
and stderr from the incremental `lake build` invocation is retained in
`verification/build-output.txt`; its brevity reflects reuse of unchanged build
artifacts, not truncation to a tail. The manuscript SHA256 was rechecked unchanged.

Scoped independent completion review passed for all new targets in
`docs/source-reviews/bijection-height-review.txt` (raw JSON retained; exit0,
is_error=false, no permission denials; Claude Sonnet5.5 High). It covers the
actual reverse inverse, equivalence, uniform transport, coin regrouping,
finite-height estimate, parameter choices and uniform logarithmic rate.
Actual types are in `bijection-height-types-output.txt`.

`encodes_of_decodes` discharges the previously conditional source-path edge
premise using genuine internal and terminal decoder edges. `encode_decode_eq`
and the earlier `decode_encode` yield the actual `wordTreeEquiv`. The general
`map_uniformWord_decode_general` transports the actual uniform word law to the
uniform degree fibre without a compression premise; the reviewed compressed
source wrapper is preserved. A separately exported source edge-union equality
remains an obligation even though all raw-slice edges used in the inverse are
now proved.

`uniformWordLaw_height_lt_le_exp` uses the actual joint iid coupling and
measure-preserving consecutive block regrouping to obtain the exponential
short-height bound. `exists_uniformWord_short_height_rate` chooses the mass
allowance before the cutoff, then the prefix fraction, and proves a rate tending
to zero uniformly over all valid vectors with the required mass bound. The
block length is `ceil(2*M*log n)`; one fewer edges still strictly exceeds
`M*log n` eventually. This checks the needed finite probability argument and
bypasses the source's full almost-sure longest-run limit, which remains open.

The final random-degree mixture and admissible-filter assembly are being
checked separately. This entry makes no new named-main-theorem completion claim.

### Universal main theorem complete

**Source `thm:height_critical0` is proved and independently reviewed in full.**
`Universal.critical_height_width` combines height/log(size) divergence in
probability at every real threshold with width/size convergence to zero, under
only `Law.IsCritical μ`. Both limits use `Law.admissibleAtTop μ`. For the unary
critical law this filter is bottom because no finite conditioned tree exists;
for non-unary critical laws its nontriviality was proved earlier.

The final height mixture uses positive-mass degree fibres of the actual labelled
tree law, derives validity from a witness tree, applies genuine conditional
uniformity and the actual decoder transport, then adds the high-degree
exceptional probability. The cutoff is chosen after the mass allowance and
before the uniform logarithmic rate. The exact ratio statement handles all real
thresholds and eventually positive log(size). This discharges U07 without an
extra probabilistic or analytic assumption.

Evidence: **3536 integrated build jobs**, **212 selected axiom exports**, only
`propext`, `Classical.choice` and `Quot.sound`; actual types in
`docs/source-reviews/universal-types-output.txt`. Scoped completion PASS is in
`docs/source-reviews/universal-completion-review.txt`, Verdict1; raw Sonnet5.5High
JSON retained (exit0, is_error=false, no permission denials). Focused new-module
checks were clean in `/tmp/critical-trees-universal-main-build.log` and the
width-ratio check. The incremental full-build capture is complete stdout/stderr.
No Comparator or full Palomar check is claimed.

There are now **7 of 23 named results** completed and reviewed, plus the degrees
remark. Optimality, Cauchy and all retained substantive/bypassed obligations
remain. The finite-block route proves the main theorem without certifying the
source's full almost-sure longest-run assertion.

The same review's Verdict2 passed the exact early corrected O03 targets in
`verification/OptimalityRatioTargets.lean`: division-free maximal-degree ratio
inequality and positive-denominator real quotient. Actual elaboration is in
`docs/source-reviews/optimality-ratio-interface-output.txt`. These are not yet
proved. The printed unguarded quotient remains a recorded false source form;
the later optimality application must establish denominator positivity.


### Corrected maximal-degree ratio complete; uniform LLT target reviewed

Corrected source `lem:large_degree_is_large` (O03) is proved and independently
reviewed. `Optimality.maxDegree_restricted_ratio` is the division-free ENNReal
inequality; `maxDegree_restricted_ratio_real` gives the literal real quotient
when the exceptional atom and residual sum probability are positive. The
source's unguarded quotient remains a false original form (R3). The later
optimality application must prove those positivity facts. The restriction
nonemptiness witness expresses the source's implicit positive retained mass;
the preserved admissible-size hypothesis is unused by the stronger proof.

The proof checks the actual maximum-degree event through the degree-multiset
law, actual PMF restriction, finite iid product normalization, disjoint
exceptional-coordinate events and their exact coordinate factorization. It
uses scalar cancellation of the retained-mass power, rather than dividing by
the probability of a large degree as the source does. This avoids requiring
positivity of that event. Source cutoff shifts and residual sum indices are
checked. It does not prove `prop:largedegree` or the optimality main theorem.

Evidence: default `lake build` passed **3543 jobs**; the batched axiom probe
passed for **223 selected exports**, with only `propext`, `Classical.choice`
and `Quot.sound`. All seven new modules also passed focused checks. Actual
export types are in `docs/source-reviews/ratio-llt-types-output.txt`. Independent
Claude Sonnet5.5 High completion PASS: `ratio-llt-review.txt`, Verdict1; raw JSON
retained, process exit0, `is_error=false`, no permission denials. The default
build output is the complete incremental stdout/stderr capture, not a fresh
rebuild of cached dependencies. Root generated this evidence after freezing the
source files; no manifest or separate evidence cache was introduced.

There are **8 of 23 named results** completed and reviewed, plus the degrees
remark. Corrected results are counted as corrected coverage. This count is not
an estimate of the fraction of work remaining.

The same review's Verdict2 passes the exact corrected O01 uniform LLT target
in `verification/UniformLocalLimitTarget.lean`. Both missing source factors
are restored: sigma multiplying the lattice probability, and the standard
Gaussian density factor. Constants precede the law quantifier; the carrier is
all integer laws, with actual third-moment integrability and no extra mean-zero,
criticality, support or variance assumptions. O01 remains **unproved**. Moment
and characteristic-function helpers are now under development outside the
entry-point import closure. O02's bounded-gap repair and all other optimality,
Cauchy and retained source-argument obligations remain open.


### Corrected uniform lattice local limit theorem complete

**O01 / source `lem:local` is proved in corrected form and independently
reviewed.** `Optimality.uniform_local_limit` has precisely the previously
reviewed target: actual arbitrary integer iid laws, actual mean and variance,
finite absolute third moment, the two adjacent atom bounds, and raw second/third
moment bounds. Both source normalization errors are corrected. Constants are
selected before the law; the proof even works with the fixed threshold $N=1$.
The manuscript itself is unchanged, and its false original form remains R4.

The route is a substantive departure from the printed proof. Removing equal
masses from the two adjacent atoms gives quadratic characteristic-function
contraction on the entire fundamental Fourier interval. A global cubic
imaginary-exponential remainder, proved using real-segment derivative bounds,
is integrated without an exponential-moment assumption. A finite-power
comparison then gives the rescaled Gaussian error. The actual iid product-sum
pushforward, Fourier Jacobian, centering phase and Gaussian normalization are
proved. Integrable polynomial Gaussian bounds control the interior, while a
weighted first Gaussian moment controls the exterior. Actual moment bounds
make every constant uniform over the law.

The final export discharges all conditional Fourier/helper hypotheses. It
assumes no mean-zero condition, criticality, finite support, lower support bound,
variance bound beyond the source hypotheses, or unproved analytic estimate.
Petrov Lemma V.1, the printed reversed cutoff implication, and the printed
outer-region argument are bypassed and are not certified by this alternative
proof. They remain retained source-argument obligations. This does not close
O02, optimality, or Cauchy asymptotics.

Evidence: **3556 integrated jobs**, **254 selected axiom exports**, only
`propext`, `Classical.choice` and `Quot.sound`. The source-shaped no-hole example
and elaborated actual types are in `verification/UniformLocalLimitEvidence.lean`
and `docs/source-reviews/llt-completion-types-output.txt`. Scoped completion
PASS: `docs/source-reviews/llt-completion-review.txt`; raw Sonnet5.5 High JSON
retained, exit0, `is_error=false`, no permission denials.

Coordinator evidence clarification: all thirteen new integrated modules passed
focused checks without remaining warnings. Final headline/dependency output is
`/tmp/critical-trees-uniform-llt2.log`; Fourier-integral assembly is in
`/tmp/critical-trees-local-integral3.log`; the separate Gaussian tail helper is
in `/tmp/critical-trees-gaussian-tail3.log`. The reviewer did not inspect those
focused logs. Contrary to one minor sentence in the review, that separate tail
helper's axiom closure **is** explicitly printed in `verification/axioms-output.txt`
(line307 at this checkpoint); it is not needed by the main export. No new build
or proof change is inferred from that clarification. No Comparator or full
Palomar verification is claimed.

There are now **9 of 23 named results** proved and independently reviewed, plus
the degrees remark. Corrected results are explicitly counted as corrected
coverage. This is not a percentage of the remaining effort.

O02 is next. General finite-weight probability normalization is being developed
outside the integrated entry-point closure. Read-only exploration suggests a
same-midpoint-tilt argument for bounded integer gaps, which would cancel the
same tilted variance in the relative LLT and avoid a separate variance-continuity
proof. This is a proposed repair requiring an exact interface and independent
review before sustained proof work; R5 remains open.


### O02 early statement checkpoint, 3 November 2026

`verification/LocalDeviationTarget.lean` passed elaboration; the exact full
`lem:localLDP` target, with actual `unaryPerturbationLaw`, passed independent
Claude Sonnet5.5 High statement review in
`docs/source-reviews/local-deviation-early-review.txt`. This includes bounded
positive integer gaps and uniform constants before the varying parameters.
The target is an unproved proposition, not a completed paper result.
The reviewer also found no mathematical gap in the proposed two-regime repair.
The finite weighted laws, unary perturbation and generic exponential law have
focused passing checks; derivative and product-transport support is in progress
outside the integrated import closure. R5 remains open until the proof is complete.
The proposed route bypasses the source's reversed monotonicity in the perturbation,
variance continuity and differentiation of the inverse tilt/rate; those source
arguments remain recorded completion obligations. No manuscript edit was made.


### Integrated finite-tilt support milestone, 3 November 2026

Current `lake build` passes **3575 jobs** (`verification/build-output.txt`, exit0).
The batch in `verification/Axioms.lean` has **290 selected exports**, all with only
`propext`, `Classical.choice`, and `Quot.sound` (`axioms-output.txt`, exit0).
The count of completed, independently reviewed named results remains **9 of23**,
plus the degrees remark. O02, the main optimality theorem and Cauchy results remain open.

The new support proves the actual finite weighted PMF, its exponential tilt,
integer image, exact change of measure for genuine integer iid sum events,
mean derivative equal to actual variance, strict positivity from distinct positive
atoms, bounded-support variance and moment estimates, and rate minimization.
For the actual unary family it proves starting mean at most $-\delta$, uniform
existence of all prescribed means $-\delta+s$ for $0\le s\le\delta$, a lower bound
$s/(K+1)^2$ on the tilt, and uniform strictly positive atoms at $-1$ and $0$.
`UniformNearMean` gives an explicit uniform Gaussian-center error;
`eventually_uniform_near_mean_mass_ratio` proves denominator positivity and a
uniform bound $1+\eta$ for the same law at sizes $m$ and $m-1$ with bounded
residuals. This is the essential bounded-gap comparison, not the completed
local-deviation estimate.

The actual tilted-law interface passed Claude Sonnet5.5 High independent review
in `docs/source-reviews/unary-tilt-review.txt`; raw JSON reports no errors or
permission denials, actual Sonnet5.5 usage, and terminal exit0. The review checked
actual atom/integral semantics and the empty-sample change-of-measure boundary.
The exact full O02 target and repaired route retain the earlier independent pass.
New support types are in `verification/TiltSupportEvidence.lean` and its saved
output. The new support claims have independent completion PASS in
`docs/source-reviews/tilt-support-review.txt` (Sonnet5.5 High, exit0, no errors
or permission denials). The reviewer inspected all ten printed support types
and their standard-only axiom closures, not the total query count; root verified
all290 closures. This pass does not certify O02.

Substantive proof departure: a fixed higher positive atom supplies the explicit
common upper parameter $L=1/\nu_j+1$, using total mass at most one and steps at least
$-1$. IVT gives existence without a limit at infinity or inverse continuity.
Exponential minimization gives rate comparison without differentiating the inverse
tilt. The same-law ratio cancels variance directly. The printed max-support limit,
continuity arguments, rate derivative, and incorrect perturbation monotonicity
are not certified by these alternatives; keep their existing obligations and R5.
The latest interface review's comment suggesting an upper-tilt limit is necessary
is only a proposed route, not a requirement: the earlier independent route review
already validated a finite positive upper tilt followed by IVT. Manuscript unchanged.


### O02 full proof implemented; completion review pending

`Optimality.local_deviation_ratio` now proves the full, unchanged source-shaped
`lem:localLDP`, including bounded positive integer gaps. Its companion
`local_deviation_ratio_with_positive_denominator` proves actual denominator
positivity under the same assumptions. The focused headline and both regimes
pass; the integrated build passes 3586 jobs. The coverage count remains 9 pending
independent completion review. The 307-export axiom batch and exact source-shaped no-hole example both pass.

For $a=\delta/(4(K+1)^2)$, the common decay factor is $q=\exp(-a/4)$. The large-gap route uses
three prescribed-mean tilts and the uniform two-law near-mean comparison; the
small-gap route uses one midpoint tilt and the ratio tending to one. An explicit
large-gap cutoff absorbs the coarse constant; the two eventual thresholds combine.
The proof keeps real powers throughout, so it does not require a final conversion
of real powers to natural powers. Integer lattice gaps are proved to be at least $1$
in the bounded case. The original R5 source argument remains unrepaired in the
manuscript; its claim is proved by the recorded alternative route.


### O02 completion review passed, 3 November 2026

`docs/source-reviews/local-deviation-completion-review.txt` gives PASS for full
statement fidelity, proof correspondence and completion. Raw Claude JSON reports
actual Sonnet5.5 usage, no errors or permission denials; terminal35031 exited0.
The reviewer checked the actual headline and its exact-type example, both gap
regimes, the uniform constant order, genuine product probabilities, integer gap1,
endpoint r=δ, and the positive-denominator companion. Earlier valid support reviews
were reused. Root verified all307 standard-only axiom closures; the reviewer
inspected the main and regime closures, not every query count.

Current integrated evidence: **3586 jobs**, **307 selected axiom exports**,
all exit0, and the exact source-shaped no-hole example in
`verification/LocalDeviationEvidence.lean`, output
`docs/source-reviews/local-deviation-completion-types-output.txt`, exit0.
The original named lemma is now complete, bringing the count to **10 of23** plus
the degrees remark. Optimality and Cauchy main results remain open. O04 is next;
no full inventory completion, publication or Palomar verification is claimed.


### Historical O04 completion milestone — 3 November 2026

`Optimality.large_degree_limsup` now proves the exact unchanged
`prop:largedegree`: for every function tending to infinity, one actual critical
law has strict large-degree event limsup one along admissible sizes.
`large_degree_subsequence` supplies the same law with positive zero/unary atoms,
strictly increasing admissible sizes and event probabilities tending to one.
Independent Claude Sonnet5.5 High completion review passed: `docs/source-reviews/large-degree-completion-review.txt`. Raw JSON records the actual model, no error and no permission denials; terminal75131 exited0. Reviewed named coverage is now11 of23, plus the degrees remark. This is not an effort fraction.

The finite-prefix recursion, geometric deficit, infinite mass and first-moment
limits, actual unary completion, restricted-law equality and final probability
bounds are proved. The corrected retained invariant is first moment = total mass,
followed by adding the residual mass at one. The original source mean1 sentence
remains recorded as false. The construction starts with support0,1,2 and indexes
new support points from3. The factor10 ceiling slack proves a strict threshold,
which is needed for the original strict event. No positivity, monotonicity or
sublinearity assumption on the arbitrary function was added.

The paper's sparse construction and actual ratio application are checked through
these invariants and laws. O02's previously reviewed alternative two-regime proof
is used; its bypassed printed arguments remain explicit obligations. This did
not complete O05/O06/O07 or the Cauchy main results at that checkpoint. The current
O07 completion below does not certify its bypassed source arguments.

Current evidence: full `lake build`4168jobs, exit0;337 selected axiom closures,
all only `propext`, `Classical.choice`, `Quot.sound`; exact source-shaped no-hole
examples in `verification/LargeDegreeEvidence.lean`, output
`docs/source-reviews/large-degree-completion-types-output.txt`, exit0. The source
hash is unchanged. No publication, Comparator or Palomar preflight is claimed.

The O04 reviewer checked the construction and probability proof correspondence,
reusing the unchanged passing O02/O03 reviews. No actionable mathematical issue
was found. The stale `UnaryPerturbation.lean` introductory comment still calls
O02 unproved; this is a cosmetic cleanup for a later coherent edit/check.


## Optimality completion checkpoint — 3 November 2026 (historical 4184-job milestone)

`CriticalTrees.Optimality.critical_short_wide` in `Optimality/Main.lean` proves
source `thm:critical_short_trees0`, lines 282–289, unchanged: for every
$f:\mathbb N\to\mathbb R$ tending to infinity, one actual critical offspring law
has both strict-event probability limsups equal to one along
`Law.admissibleAtTop`. The height threshold is $f(n)\log n$ and the width threshold
is $n/f(n)$. No global positivity, monotonicity or sublinearity condition on $f$
was added. The proof uses the same critical law and the same strictly increasing
admissible subsequence for the two probability limits.

Evidence for this integrated milestone:

- Full build: **4184 jobs**, exit0, `verification/build-output.txt`, terminal89058.
- Axiom batch: **357 selected exports**, exit0, `verification/axioms-output.txt`,
  terminal21796; every closure uses only `propext`, `Classical.choice`, `Quot.sound`.
- Exact source-shaped, no-hole examples and supporting tail type:
  `verification/OptimalityEvidence.lean`; actual elaboration in
  `docs/source-reviews/optimality-completion-types-output.txt`, terminal86642, exit0.
- Independent completion PASS for the exact headline and supporting fixed-degree
  height bound: `docs/source-reviews/optimality-completion-review.txt`, raw JSON
  `optimality-completion-claude.json`, terminal45636, exit0. Actual model was
  Claude Sonnet5.5 High; `is_error=false` and no permission denials. This was a
  read-only review of the current source and saved evidence, not a fresh rebuild
  by the reviewer. Unchanged Foata–Fuchs, O04, labeling and conditional-mixture
  dependencies reused their previous reviews.

The new direct height argument is proved through actual finite carriers and laws.
`ParentAssignmentWord` identifies a parent assignment with its root and a
fixed-multiplicity word. A tall tree has a simple parent segment avoiding a
marked vertex. The history-indexed position permutations in `AdaptiveCylinder`
remain injective because the image prefix recovers the history and hence the
permutation; adaptivity is not replaced by independence. The injection and the
sum over root/start labels give the factor $n^2$.

`PrefixAvoidanceCounts` proves the exact double count and the nonnegative
recurrence; empty histories require no negative conditional factor.
`PrefixAvoidance` gives exponential decay. The checked fixed-degree tail is

$$
\mathbb P(\mathsf{Height}>2L+1)
\le n^2\exp\!\left(-\frac{d(v)L}{n-1}\right).
$$

The proof treats $L>n-1$ as an empty tall-tree event. The genuine conditional
degree mixture, actual labeling height/max-degree bridges, and ceiling estimates
then give the size-conditioned height bound. Finally, O04 is applied to $g=f/16$;
the eventual threshold comparisons and width at least maximal degree yield both
limits on the same law and subsequence. The integrated headline has no assumed
height estimate, degree estimate or missing sampling conclusion.

This proves the O07 headline, not every argument used by the paper for it.
**O05 (AD22 stochastic order), O06 (one-hub majorization/composition and
stars-and-bars), the square-root/sublinear-function reductions, and the stronger
printed $o_{\mathbb P}$/$\omega_{\mathbb P}$ arguments remain explicitly
unproved.** The direct parent-assignment argument bypasses them. The full
almost-sure longest-run assertion, word multinomial count/example 60 and all
other retained inventory obligations also remain. No full-paper completion,
publication, Comparator or Palomar preflight is claimed. The source and pinned
toolchain are unchanged.

## C06 survival-helper checkpoint — 3 November 2026 (historical 4195-job milestone)

The actual critical-law C06 helper is proved and independently reviewed:
`Cauchy.survival_ratio_bound` and `exists_survival_ratio_bound` hold for every
critical non-unary PMF and every $n\ge0$. The constant is explicitly
$2/(1-\mu_0)^2$. The actual residual tail series, survival recurrence and
finite-tree height semantic bridge are also proved and reviewed. This is not
yet the full source Cauchy result: the local-Cauchy $\mathrm H_\mu$ interface and
$\ell(s)=\ell_\star(1/s)$ scaling bridge remain unformalized. Named-result
coverage therefore stays **12 of 23, plus the degrees remark**.

Evidence at that checkpoint:

- Full build: **4195 jobs**, exit0, `verification/build-output.txt`, terminal89967.
- Axiom batch: **371 selected closures**, exit0, `verification/axioms-output.txt`,
  terminal64535, using only `propext`, `Classical.choice`, `Quot.sound`.
- Exact no-hole series/recurrence/estimate examples and supporting height types:
  `verification/SurvivalEvidence.lean`, with actual elaboration in
  `docs/source-reviews/survival-completion-types-output.txt`, terminal24039, exit0.
- Independent completion PASS: `docs/source-reviews/survival-completion-review.txt`
  and its raw JSON, terminal41892, exit0. Actual reviewer Claude Sonnet5.5 High;
  `is_error=false`, no permission denials. The review checked the current source
  and saved build/axiom evidence, without running a fresh build. Prior-reviewed
  branching, atom and normalization proofs were reused by their statements.

Integrated Cauchy modules are `SurvivalDefinitions`, `TailCoefficients`,
`PGFSeries`, `ResidualSeries`, `SurvivalRecurrence`, `ResidualBounds`,
`SurvivalEstimate` and `SurvivalHeight`. Generic `NatTailSum`, `PowerPrefix`
and `BernoulliDeficit` are integrated dependencies. The tail coefficients are
summable with sum $\mu_0$; the series identity holds on $[0,1]$, including both
endpoints. Recurrence holds for every PMF, with the zero-survival case handled
using $G(1)=1$. Positivity in the non-unary critical case supplies every
nonzero denominator in the ratio estimate.

The finite-height bridge is **complete**: the actual embedding satisfies
`t.toLocallyFinite ∈ extinctBy n ↔ t.height < n`, including $n=0$. Actual
almost-sure finiteness and the existing restricted sum of weighted Dirac masses
give survival as the real sum of finite-tree offspring weights over height at
least $n$. No size-conditioned or auxiliary law replaces this distribution.
The real tail series has no separately exported summability lemma yet; a later
consumer needing one must establish it from the finite ENNReal sum.

The printed derivative/integration route is bypassed, not certified. The proof
uses the termwise Bernoulli-deficit cross inequality, the recurrence and the
bound $1/(1-t)^2\le1+2t/(1-\mu_0)^2$. The source strict derivative bound and
exponential majorant remain unproved source arguments. The reviewed helper is
stronger in its index range but is not counted as a completed named Cauchy lemma
until the remaining source-facing scale/local-Cauchy bridges are discharged.

## C07 inverse-survival checkpoint — 3 November 2026 (historical 4210-job milestone)

The actual inverse bridge and critical-law forms of corrected `lem:2` and
`lem:3` are proved, integrated and independently reviewed:
`Cauchy.inverse_survival_bounds` and `inverse_log_div_tendsto_zero`.
**Coverage remains 12 of 23 named results, plus the degrees remark**, pending
the source local-Cauchy and scale-function bridges. Universal and optimality
main results remain complete; final Cauchy theorems remain open.

- Full integrated build: **4210 jobs**, exit0, `verification/build-output.txt`,
  terminal54947.
- Axiom batch: **389 selected closures**, exit0, `verification/axioms-output.txt`,
  terminal40660. Root checked every closure against the permitted set
  `propext`, `Classical.choice`, `Quot.sound`.
- Exact no-hole evidence was actually run with
  `lake env lean verification/InverseSurvivalEvidence.lean`: terminal6734,
  **confirmed exit0**, output
  `docs/source-reviews/inverse-survival-completion-types-output.txt`.
  This coordinator-confirmed command/status resolves the reviewer's uncertainty
  about whether the examples had been elaborated; no rerun is being claimed.
- Independent completion review: **PASS** for the inverse bridge, corrected
  `lem:2`, and `lem:3`, `docs/source-reviews/inverse-survival-completion-review.txt`,
  raw JSON `inverse-survival-completion-claude.json`, terminal38900 exit0,
  actual Claude Sonnet5.5 High, `is_error=false`, no permission denials.
  Early review terminal19795 also passed. The completion reviewer used saved
  evidence, did not rebuild, and inspected axioms partly by targeted grep;
  root's full closure check supplies the all-389 assertion above.

`ResidualRegularity`, `InverseDefinitions`, `IntegralScale`, `InverseScale`,
`InverseContinuity`, `GenerationIntegral`, `ScaleDerivative`, `InverseIntegral`,
`InverseBounds`, `InverseLogLimit` and `SurvivalLimit` are integrated with the
previous C06 modules. `PositiveIntegralScale` and `AntitoneSumIntegral` are
integrated generic dependencies. They are no longer pending or unintegrated.

The actual integral is continuous and strictly antitone on $(0,1]$, with range
$[0,\infty)$. Both identities of its restricted `Function.invFun` inverse are
proved. A genuine order isomorphism gives continuity of this actual inverse;
its limit at infinity is zero. The substitution theorem is proved using
interior derivatives and continuity on the actual image, including the safe
endpoint $V_\star(1)=0$.

Strict endpoint rectangles give the actual generation-integral bounds and
strict telescoped lower bound. Corrected `lem:2` requires $n\ge1$: the printed
strict claim is false at zero. The proof uses $Q_i\le F(i)$ for all $i\ge0$,
retains the left-endpoint correction $h(0)$ in the sum/integral comparison, and
absorbs it into a constant independent of $n$. The printed opposite comparison
and strict $Q_0<F(0)$ are not used. For `lem:3`, the actual nonnegative antitone
$\ell\circ F$ tends to zero; its integral average is bounded by its discrete
Cesàro average, so $\log F(n)/n\to0$. This replaces the printed epsilon split.
All these helpers hold for arbitrary critical non-unary laws, without a
local-Cauchy or regular-variation premise. The bypassed derivative/exponential
route remains unproved.

## Scale-bridge and local-survival checkpoint — 3 November 2026 (historical 4219-job milestone)

The scale bridges and exact local survival exports have independent completion
PASS in `docs/source-reviews/scale-bridge-completion-review.txt`, raw JSON
`scale-bridge-completion-claude.json`, terminal38051 exit0, actual Claude
Sonnet5.5 High, `is_error=false`, no permission denials. The review justifies
counting source `lem:1`, corrected `lem:2` and `lem:3`: **15 of 23 named results,
plus the degrees remark**. This remains a count of results, not effort or
full-paper coverage. Final Cauchy main theorems remain open.

Current integrated evidence, recorded in
`docs/source-reviews/scale-bridge-check-status.txt`:

- `lake build`: **4219 jobs**, terminal72582 exit0,
  `verification/build-output.txt`.
- `lake env lean verification/Axioms.lean`: **401 selected closures**,
  terminal73802 exit0, `verification/axioms-output.txt`. Root parsed all 401:
  only `propext`, `Classical.choice`, `Quot.sound` or an empty axiom set.
- `lake env lean verification/ScaleBridgeEvidence.lean`: terminal60217 exit0,
  `docs/source-reviews/scale-bridge-completion-types-output.txt`. Exact examples
  have no holes. The review relied on these coordinator-confirmed runs, without
  rebuilding or re-reading unchanged general survival proof bodies.

`ScaleDefinitions`, `ScaleBridges`, `LocalMass`, `LocalSurvival`,
`SurvivalScaleLimit` and `InverseRealLogLimit` are integrated, as are generic
`ReciprocalIntegral`, `SlowVariationNonzero` and `MonotoneSublinear`. Earlier
inverse and survival modules remain integrated with reusable passing reviews.
The PGF-defined $\ell_\star$ identity and
$V_\star(s)=V(1/s)$ on $0<s\le1$ are proved; reciprocal substitution uses actual
continuous integrands and a derivative on a positive finite interval.
Slow variation of $\ell_\star$ or $V$ is not included in their definitions and
has not been proved.

`local_survival_ratio_bound`, `local_inverse_survival_bounds` and
`local_inverse_log_div_tendsto_zero` take explicit criticality, ratio slow
variation of a real witness $L$, and the local mass formula for integers
$n\ge1$. They derive non-unarity, rather than assuming it. These hypotheses
are weaker than the standard measurable, eventually positive source reading;
the source sequence/floor reading also specializes by choosing its own step
witness. No real-witness/floor converse is needed for these three counts.
The separate reviewed `survival_eq_tsum_height_of_critical` supplies
$Q_n=\mathbb P(\mathsf{Height}\ge n)$ semantics. There is no combined
local-wrapper/height-probability packaging theorem being claimed.

R6 remains explicit: `lem:2` is corrected to $n\ge1$, the endpoint term is
retained and absorbed, and $Q_i\le F(i)$ allows equality at zero. The printed
derivative/exponential proof is bypassed and unproved; the logarithmic estimate
uses checked Cesàro comparison. General critical-law consequences include the
real-argument logarithmic limit and $V_\star(Q_n)/n\to1$. None silently proves
the remaining C01/C08 asymptotics.

## C01 interface and UCT/Potter checkpoint — 3 November 2026 (historical 4234-job milestone)

`IsLocalCauchy` and its canonical-profile specialization, local non-unarity,
eventual support, eventual admissibility and scalar scale limits are integrated
and independently reviewed. The generic measurable moving-shift, compact
uniform-convergence and one-sided Potter proofs are also complete. Review:
`docs/source-reviews/local-cauchy-completion-review.txt`, raw JSON
`local-cauchy-completion-claude.json`, terminal80269 exit0, actual Claude
Sonnet5.5 High, `is_error=false`, no permission denials. Named coverage remains
**15 of 23, plus the degrees remark**. This does not complete tail Karamata,
`lem:equiv`, `rk:anbn` or the Cauchy main theorems.

Evidence for the unchanged integrated review inputs is recorded in
`docs/source-reviews/local-cauchy-check-status.txt`:

- `lake build`: **4234 jobs**, terminal84578 exit0,
  `verification/build-output.txt`.
- `lake env lean verification/Axioms.lean`: **421 selected closures**,
  terminal54363 exit0, `verification/axioms-output.txt`. Root parsed all 421;
  only `propext`, `Classical.choice`, `Quot.sound` or an empty axiom set occurred.
- `lake env lean verification/LocalCauchyEvidence.lean`: terminal77603 exit0,
  `docs/source-reviews/local-cauchy-completion-types-output.txt`.
- The reviewer read the exact interface, generic proof closure and evidence,
  but did not rerun commands or independently establish output/source freshness.
  Those facts rest on the coordinator's unchanged-input confirmation. The
  reviewer spot-checked the new axiom closures; root performed the full parse.

`LocalCauchyDefinitions`, `LocalCauchy`, `ScaleLimits` and `Law/EventualAdmissible`
are integrated. `IsLocalCauchy` explicitly uses `Law.IsCritical`, a measurable,
eventually positive real witness $L$, ratio slow variation and the local mass
formula for integers $n\ge1$. No tail theorem, UCT, Potter bound or scale
estimate is a field. The canonical profile is measurable and nonnegative;
self-ratio convergence makes it eventually positive, giving the proved
canonical-to-real-witness direction. The converse remains unproved and is not
needed for this interface or the three counted survival lemmas. The duplicate
`StableTrees.IsCritical` predicate still requires care across APIs.

Local eventual positive support supplies stars of every sufficiently large
size, so `admissibleAtTop_eq_atTop` is a proved equality, not an assumed
aperiodicity property. `ellStar_tendsto_zero` holds for every critical law,
including unary. `scaleIntegral_tendsto_atTop` holds for critical non-unary
laws via the actual logarithmic lower bound, without needing Karamata or slow
variation of $V$. Slow variation of $\ell_\star$ and $V$ remains open.

The generic proof closure uses convergence in measure on finite intervals,
translation-invariant bad-set volume and a union-bound good-point argument.
It proves measurable moving-shift convergence, then convergence along moving
compact arguments, and finally uniformity by a compact-subsequence
contradiction. Logarithmic coordinates give UCT on compact positive scale
factors. Uniform unit-shift bounds give linear logarithmic growth and the
one-sided upper Potter bound. **No monotonicity of $L$ or hidden uniform-limit
premise is assumed.** The available bound is upper one-sided, sufficient for
the planned tail domination; no two-sided Potter theorem is claimed.

## Integer tail Karamata checkpoint — 3 November 2026 (historical 4241-job milestone)

`Cauchy.local_tail_karamata` and `tail_probability_ratio_tendsto_one` prove the
actual integer-threshold probability-tail equivalence in source line 714:
$\mathbb P(Y\ge n)\sim L(n)/n$. Independent completion PASS:
`docs/source-reviews/tail-karamata-completion-review.txt`, raw JSON
`tail-karamata-completion-claude.json`, terminal76367 exit0, actual Claude
Sonnet5.5 High, `is_error=false`, no permission denials. This closes an unnamed
source assertion; named coverage remains **15 of 23, plus the degrees remark**.
The first-moment/PGF-residual equivalent on the same source line is still open.

Current integrated evidence is recorded in
`docs/source-reviews/tail-karamata-check-status.txt`:

- `lake build`: **4241 jobs**, terminal99527 exit0,
  `verification/build-output.txt`.
- `lake env lean verification/Axioms.lean`: **431 selected closures**,
  terminal83891 exit0, `verification/axioms-output.txt`; root parsed all 431,
  finding only `propext`, `Classical.choice`, `Quot.sound` or an empty set.
- `lake env lean verification/TailKaramataEvidence.lean`: terminal69220 exit0,
  `docs/source-reviews/tail-karamata-completion-types-output.txt`.
- The review checked the source, changed proofs and saved evidence, without
  rerunning commands or independently verifying source/output freshness. Its
  full-batch trust rests on the coordinator's unchanged-input and axiom-parse
  confirmation; older axiom lines were not all re-read by the reviewer.

`FloorIntegral`, `SlowVariationMovingRatio`, `TailKernelLimit`, `TailKernelBound`,
`TailKernelIntegral`, `TailKernelConvergence` and `TailKaramata` are integrated.
The actual floor-step integral is exactly the PMF tail mass. Positive dilation
identifies its normalized integral with $n\mathbb P(Y\ge n)/L(n)$; UCT supplies
the moving-factor pointwise limit, upper Potter supplies $Ct^{-3/2}$ domination,
and DCT gives the integral limit one. No criticality or monotonicity of $L$ is
needed by the witness-level theorem. The local-Cauchy wrapper uses the exact
coefficient $n^2\mu_n=L(n)$ for $n\ge1$ and eventual positivity ensures genuine
ratio semantics.

This theorem is for integer thresholds. Real thresholds, arbitrary quantiles,
fixed-shift tail equivalence and their actual floor/ceil event identities remain
separate work. In particular, the source's printed replacement of
$|X|>a_n$ by $Y\ge a_n+2$ is exact only at appropriate integer thresholds;
arbitrary real quantiles require a corrected floor/ceil expression. Do not use
the displayed integer shorthand as an unproved real event identity.

## First-moment completion checkpoint — 3 November 2026 (historical 4254-job milestone)

The actual critical first moment is integrable; every real-threshold truncated
moment has a genuinely summable atom series and tends to zero. Under
`IsLocalCauchy`, the tail mean is positive at **every real threshold**,
`local_coefficient_tailFirstMoment` supplies that positivity together with the
coefficient/tail ratio limit zero, and `tailFirstMoment_slowlyVarying` proves
slow variation on **real arguments**. All are now proved and integrated.
Independent completion **PASS** is recorded in
`docs/source-reviews/tail-mean-completion-review.txt`, raw JSON
`tail-mean-completion-claude.json`, terminal1626 exit0, actual Claude Sonnet5.5
High, `is_error=false`, no permission denials. Named coverage remains
**15 of 23, plus the degrees remark**.

Current mechanical evidence, recorded in
`docs/source-reviews/tail-mean-check-status.txt` (21:54 CET, unchanged inputs):

- Full `lake build`: **4254 jobs**, terminal35597 exit0,
  `verification/build-output.txt`.
- `lake env lean verification/Axioms.lean`: **460 selected closures**,
  terminal3172 exit0, `verification/axioms-output.txt`; root parsed all 460,
  finding only `propext`, `Classical.choice`, `Quot.sound`.
- `lake env lean verification/TailMeanEvidence.lean`: terminal31094 exit0,
  `docs/source-reviews/tail-mean-completion-types-output.txt`. Exact no-hole
  examples include the Summable companion, actual series, vanishing limit,
  all-real positivity with the coefficient ratio, and real slow variation.
- The completion reviewer read the listed proof closure and exact types, but
  did not rerun checks, establish output/source freshness or read/count every
  axiom closure. Coordinator-confirmed frozen inputs and the full all-460
  parse supply those evidence assertions. Unchanged earlier reviews were reused.
- Focused checks: Basics/Positive34533 exit0 (3723 jobs), Integral21069 PASS,
  Ratio69941 exit0 (3826 jobs), SlowVariation12058 exit0 (3830 jobs);
  subsequent linter cleanup is covered by the full build.

Integrated files now include `TailMeanDefinitions`, `TailMeanBasics`,
`TailMeanPositive`, `TailMeanIntegral`, `TailKernelBand`, `TailMeanRatio`,
`TailMeanSlowVariation`, `Law/CriticalRealMean`, `Probability/TruncatedIntegral`,
`FloorRealIntegral` and `MonotoneSlowVariation`. Earlier tail, local-Cauchy and
UCT/Potter reviews remain reusable for unchanged inputs.

The initial early review approved the series/zero/real-slow-variation targets,
requiring genuine integrability and Summable companions. Those companions are
now kernel checked. The old quotient-only target was incomplete under
zero-denominator totalization; revised early review37228 PASS in
`tail-mean-positive-early-review.txt` approved all-real positivity as a proved
conclusion paired with the ratio limit. That strengthened conclusion is now
proved, rather than added as an assumption.

The proof follows actual expectation and weighted floor integrals. Criticality
makes the full ENNReal first-moment sum finite; this supplies real integrability
and real series summability. Eventual positive offspring support contributes a
positive atom above every real cutoff. The fixed multiplicative band integral
converges to $\log c$; arbitrary large bands force $T(n)/L(n)\to\infty$ and
hence $L(n)/T(n)\to0$, with positivity supplied separately. Exact differences
$T(n)-T(mn)$ and this ratio give integer dilation ratios one. A proved antitone
interpolation theorem for the actual tail mean then gives real slow variation.
No monotonicity of $L$ or extra tail estimate is assumed.

These direct arguments bypass the cited Abelian theorem for slow variation
and the coefficient/tail comparison. They do **not** prove the remaining source
line714 equivalent $T(x)\sim\ell_\star(x)$, the cited general Abelian theorem,
or the ensuing slow variation of $V$. The checked actual tail properties are
recorded separately from that still-unverified paper route. Source `lem:equiv`,
`rk:anbn`, arbitrary real quantiles and their $Y$/$X=Y-1$ compatibility, rapid
variation, stable limits, KR19 and final Cauchy theorems remain open. The integer
$+2$ threshold caveat, derivative/exponential bypass, R6 and other obligations
are unchanged.

## Current actual Abelian equivalent and scale-regularity completion — 3 November 2026

`ellStar_div_tailFirstMoment_tendsto_one` now proves the actual real-argument
PGF residual equivalent $\ell_\star(x)/T(x)\to1$ from `IsLocalCauchy`.
`ellStar_slowlyVarying` proves the actual scale's slow variation. Global
measurability of the PGF, residual and $\ell_\star$, positive $\ell_\star$ on
$[1,\infty)$, its continuity there and genuine finite-interval integrability
of $1/(x\ell_\star(x))$ on $[1,y]$ are also proved and integrated.
Independent completion **PASS** is recorded in
`docs/source-reviews/abelian-completion-review.txt`, raw JSON
`abelian-completion-claude.json`, terminal78155 exit0, actual Claude Sonnet5.5
High, `is_error=false`, no permission denials. Prior early Target A PASS1626
is reused; the same new review gives early PASS to all four TailScale targets.
Named coverage stays **15 of 23, plus the degrees remark**. Target B, slow
variation of $V$, remains open; its already-reviewed divergence component
alone does not supply it.

Current mechanical evidence, recorded in
`docs/source-reviews/abelian-check-status.txt` (22:09 CET, frozen inputs):

- Full `lake build`: **4262 jobs**, terminal8563 exit0,
  `verification/build-output.txt`.
- `lake env lean verification/Axioms.lean`: **494 selected closures**,
  terminal83487 exit0, `verification/axioms-output.txt`; root parsed every
  closure and found only the standard permitted axioms.
- Exact `lake env lean verification/AbelianTailMeanEvidence.lean`: terminal48750
  **exit0**, `docs/source-reviews/abelian-completion-types-output.txt`. Its
  no-hole examples check the actual equivalent, slow variation and V-integrand
  interval integrability.
- The reviewer read source/proofs and coordinator run records, did not rerun
  checks, and did not independently parse all 494 axiom closures. Root's full
  parse and frozen-input record supply those assertions.
- The atom-kernel and Abelian proofs passed focused72504 (3845 jobs, clean),
  the genuine area/Fubini proof passed45678, and regularity passed45164 after
  an import and function-eta repair. Source statements retain their reviewed
  hypotheses. Previous 4254/460 first-moment completion PASS1626 remains valid
  for its frozen historical checkpoint.

New integrated files include `ResidualAtomKernel`, `TailMeanArea`,
`AbelianTailMean`, `ScaleRegularity` and generic `SlowVariationEquivalent`,
`SlowVariationReciprocal`, `SlowVariationSmallFactor`, `SlowVariationIntegral`.
The library entry imports ScaleRegularity and its proof closure. They are no
longer unintegrated next-phase helpers.

The direct proof identifies $\ell(s)$ with an integrable actual offspring
expectation of a finite power-deficit kernel. Finite upper/lower bounds compare
$\ell_\star(x)$ with a normalized area under $T$ and with distant tail
truncations. Genuine Fubini gives the area/expectation identity. The proved
slow-variation integral mean bounds the upper side, and real tail slow variation
bounds the lower side. This proves the specific source712–718 equivalent
without importing the general cited Abelian theorem; the general BGT theorem
remains unformalized. Source696 regularity of the actual $\ell_\star$ is now
proved. The V-integrand companion requested in review1626 is also complete;
no integrability premise replaces its proof.

### Next genuine tail-integral scale targets

`TailScaleDefinitions` defines the actual
$W(y)=\int_1^y dx/(xT(x))$ and has focused PASS71101, but is **unintegrated**.
`verification/TailScaleTarget.lean` elaborated, terminal2047 exit0, as early
statements: W-integrand interval integrability, W slow variation and
divergence, $V/W\to1$, and $T(y)W(y)\to\infty$. All four have early statement
PASS in review78155; the target probes themselves contain no proof. New
`Cauchy/TailScale.lean` now has clean focused PASS31688 (3836 jobs), after
`one_mul`/beta fixes. Its exact source-premise exports are
`intervalIntegrable_tailScaleIntegrand`,
`tailScaleIntegral_slowlyVarying_and_tendsto` (W slow variation AND divergence),
and `tailFirstMoment_mul_tailScaleIntegral_tendsto_atTop`. They are frozen but
**unintegrated**, outside 4262/494. Focused evidence now passed:
`lake env lean verification/TailScaleEvidence.lean`, terminal14425 exit0,
`docs/source-reviews/tail-scale-focused-evidence-output.txt`. Its direct import
of TailScale checks three exact no-hole examples, types and six axiom closures;
root read all six, finding only standard permitted axioms and no errors. This
is separate from the root 494-closure batch. W has no completion review or
integrated milestone yet; these focused checks do not change 4262/494. V/W remains open, followed by V slow
variation (the still-open part of earlier Target B).

Generic `LogIntegralBounds` has focused target PASS80799;
`LogIntegralGrowth` and `LogIntegralSlowVariation` now have clean focused
PASS58984 (3525 jobs), including the cleaned Growth input. All LogIntegral
files and TailScaleDefinitions/TailScale remain outside 4262/494.
The next root-only focused command, if a refresh is needed, is
`lake build CriticalTrees.Cauchy.TailScale`; its frozen inputs already passed.
Then either complete V/W first for a coherent larger batch, or integrate W
with fresh default build, extended selected-axiom/evidence checks and scoped
completion review. No build or Claude review is currently active.

For the W wrapper use $H=1/T$: actual tail positivity and antitonicity give
positive monotone H, and `Probability.slowlyVarying_inv` gives its slow
variation. Available exact helpers are
`intervalIntegrable_monotone_div_id`, `monotone_log_integral_tendsto_atTop`,
`slowlyVarying_log_integral_div_tendsto_atTop`, and
`slowlyVarying_monotone_log_integral` (all in `CriticalTrees.Probability`).
They supply genuine W, W divergence/slow variation and $TW\to\infty$ without
assuming scale estimates.

The remaining V/W step needs a generic finite-prefix integral comparison:
actual integrand ratio tends to one, both finite-prefix integrals exist and
W diverges; then V/W tends to one. V slow variation must transfer using an
**eventual-positivity** version of the equivalence helper. The current helper's
positivity-for-all-real-x premise cannot hold for raw W, since $W(1)=0$ and
W is negative below one. Do not assume global W positivity. Also retain an
explicit source788 corollary $\ell_\star(y)V(y)\to\infty$, derived from the
actual equivalent, TW growth and V/W; no such proof is claimed yet.

Coordinator clarification of two false absence comments in review78155:
`pgf_eq_ellStar` already exists in `Cauchy/ScaleBridges.lean:17`, and
`ellStar_tendsto_zero` already exists in `Cauchy/ScaleLimits.lean:15`. Both were
integrated and reviewed before this milestone; they are not missing obligations
and do not need a new review. V divergence was also already proved; only the
new slow-variation/scale-comparison obligations remain.

An operational exception is recorded: the read-only TailScaleTarget check2047
had not yet reported termination when independent LogIntegralBounds25924
started. Both terminated on stable disjoint inputs, and no result corruption
was observed. This is not a claim of flawless automatic scheduling; subsequent
gates are strictly sequential.

Source `lem:equiv`, `rk:anbn`, arbitrary real quantiles and their $Y$/$X=Y-1$
compatibility (including $\lfloor a_n\rfloor+2$ at sufficiently large real
thresholds), rapid variation, stable limits, KR19 and final Cauchy results
remain open. Full real-witness/floor converse, integer $+2$ correction, R6,
derivative/exponential bypass and all other obligations are retained. No
publication, Comparator or preflight claim is made.

### Brief operational retrospective

The coordinator reports a small team: root, one native Sol Medium proof worker,
and one Claude Sonnet High reviewer, with no effort escalation. Recurrent
repairs were explicit beta/function-eta reduction, `simp`/`one_mul` normalization
and missing imports; focused gates were typically 4–6 seconds, with the full
4262-job build passing. The termination-report overlap above remains recorded.
For two Claude runs, coordinator-supplied raw `modelUsage` totals are 44283
output tokens, **including 26775 thinking tokens** (do not add them again),
54 input tokens, 140882 cache-creation tokens and 986049 cache-read tokens.
These are those two runs, not campaign-wide usage. Codex worker-token totals
are unavailable; the latest 28% weekly remaining observation was not exhaustion.
No automatic quota or scheduling enforcement is claimed. Source and pins are
unchanged; all frozen work and read-only raw review JSON are preserved.
