# Roadmap: critical trees are neither too short nor too fat

Prepared on 1 November 2026 for arXiv:2311.06163v2. The source is
`cauchy_revision.tex`, not `levy_map-final.tex`. The user confirmed this scope.
This document began as a proof plan; the current execution checkpoint records
subsequent verified results. Historical plans below are not the current queue. The companion [coverage report](FORMALIZATION_REPORT.md)
records the inventory, source findings, review status, and proof evidence.

## Publication checkpoint — 6 November 2026

The named-result campaign is complete: 23 named results and both numbered
remarks are recorded as proved and independently reviewed. The earlier proof
queue below is retained as history. Current scope and remaining unnamed
obligations are in FORMALIZATION_REPORT.md; current publication checks and next
steps are in docs/PUBLICATION_READINESS.md. GitHub publication and Palomar
verification, intake and registration are separate stages.

## Historical execution checkpoint — 3 November 2026

Execution is active and incomplete. The exact universal and optimality main
theorems are proved and independently reviewed:
`Universal.critical_height_width` and `Optimality.critical_short_wide`.
Current coverage is **15 of 23 named results, plus the degrees remark**; this
counts results, not effort. The integrated checkpoint is **4262 build jobs and
494 selected axiom exports**, all exit0, with only `propext`, `Classical.choice`
and `Quot.sound`. Evidence and proof departures are in FORMALIZATION_REPORT.
The exact optimality headline and fixed-degree height bound have completion PASS
in `docs/source-reviews/optimality-completion-review.txt`.

Corrected O01/O03, full unchanged O02, O04, both actual Foata–Fuchs inverses,
uniform word/tree transport, iid coupling, genuine conditional degree mixture
and universal results retain their passing reviews. Do not restart unchanged
dependencies. O07 is proved by direct parent-assignment/path counting: the
history-dependent permutation injection gives an $n^2$ factor, a nonnegative
prefix recurrence gives exponential avoidance, and $g=f/16$ gives the same law
and subsequence for the height and width limits. O05/O06, square-root/sublinear
reductions and the stronger printed probability assertions remain unproved.

The active branch is Cauchy. The integrated C06 critical-law helper,
`survival_ratio_bound`/`exists_survival_ratio_bound`, the actual tail series,
arbitrary-PMF recurrence and finite-tree height/extinction bridge now have
completion PASS in `docs/source-reviews/survival-completion-review.txt`.
The exact local-survival exports and scale bridges now have completion PASS
in `docs/source-reviews/scale-bridge-completion-review.txt`: `lem:1`, corrected
`lem:2` ($n\ge1$) and `lem:3` raise named coverage to 15/23 plus the degrees
remark. Explicit criticality, ratio slow variation and the local integer mass
formula suffice; non-unarity is derived. A separate reviewed theorem identifies
survival with the actual finite-tree height tail; no combined packaging theorem
is claimed. The derivative/exponential source route remains bypassed/unproved.

C07 inverse identities, range, continuity, substitution and bounds are fully
integrated. ScaleBridges, LocalMass, LocalSurvival, ReciprocalIntegral,
SlowVariationNonzero, MonotoneSublinear, SurvivalScaleLimit and InverseRealLogLimit
are integrated too. The current C01 interface and generic UCT/Potter completion review is
`docs/source-reviews/local-cauchy-completion-review.txt`, PASS. Exact evidence
is LocalCauchyEvidence, terminal77603 exit0; `local-cauchy-check-status.txt`
records that historical 4234/421 integrated checkpoint; later tail and first-moment checkpoints are below. Earlier 4219/401 and 4210/389
remain historical milestones with valid evidence for their own inputs.

The actual `IsLocalCauchy` interface is now integrated and reviewed, as are the
one-way canonical-profile witness, non-unarity, eventual positive support and
`admissibleAtTop_eq_atTop`. Scalar limits $\ell_\star\to0$ and $V\to\infty$
are proved in stronger critical-law forms. The full real-witness-to-canonical
converse and slow variation of $\ell_\star,V$ remain open.

Moving-shift convergence, compact uniformity, measurable slow-variation UCT and
one-sided upper Potter remain proved/integrated/reviewed without monotonicity
of $L$. Actual integer tail Karamata is now complete and reviewed in
`docs/source-reviews/tail-karamata-completion-review.txt`, terminal76367 PASS.
The actual probability tail satisfies $\mathbb P(Y\ge n)\sim L(n)/n$;
FloorIntegral, MovingRatio and all tail-kernel modules are integrated in the
historical 4241/431 checkpoint. TailKaramataEvidence terminal69220 exited0;
`tail-karamata-check-status.txt` records all exact commands. Named coverage
remains 15/23 plus degrees, since this is an unnamed source assertion.

The actual first-moment milestone is now proved/integrated: critical real
integrability, Summable atom series, vanishing real-threshold tails, all-real
positive local tails paired with the coefficient ratio limit, and actual real-argument tail-mean slow variation. Exact TailMeanEvidence31094 exited0; full
4254/460 checks are in `tail-mean-check-status.txt`. Focused Basics/Positive34533,
Integral21069, Ratio69941 and SlowVariation12058 passed. Completion review1626
now has **PASS** in `tail-mean-completion-review.txt` (actual Claude Sonnet5.5
High, exit0, no errors/denials). The original quotient-only finding
is repaired by the proved positivity companion; named count stays 15/23.

The direct band-integral/interpolation proof of tail-mean slow variation and
little-o bypasses the cited Abelian theorem. The next specific Abelian
equivalent is now kernel proved/integrated: actual real $\ell_\star/T\to1$,
actual ellStar slow variation and measurable/positive/continuous regularity,
and V-integrand finite-interval integrability. Current 4262/494 library checks
passed; exact AbelianTailMeanEvidence48750 exited0, recorded in
`abelian-check-status.txt`. Completion review78155 now has PASS in
`abelian-completion-review.txt` (actual Sonnet5.5 High, exit0, no errors/denials).
Named coverage remains 15/23. The general cited Abelian theorem remains open.

V slow variation remains unproved Target B (divergence alone was already
proved). All four TailScale targets now have early PASS78155. New TailScale for targets 1/2/4: genuine W-integrability, W slow
variation/divergence and TW growth. Focused gate31688 passed cleanly (3836
jobs); focused TailScaleEvidence14425 exited0 with three exact no-hole examples
and six axiom closures, all read by root as standard only. This direct-import
check is separate from the root batch. The group remains frozen/unintegrated
without W completion review, outside 4262/494. V/W remains open.
LogIntegralBounds80799 and clean LogIntegralGrowth/SlowVariation58984 passed
focused (3525 jobs); all these new inputs lie outside 4262/494. Next coordinator
optional focused refresh: `lake build CriticalTrees.Cauchy.TailScale`. Then
complete V/W first or integrate W with current default/extended axiom/evidence
checks and a scoped completion review; no new paper completion is claimed.
Use H=1/T and the proved positive-monotone logarithmic-integral helpers.

Then prove the finite-prefix integral comparison giving V/W→1, extend
slow-variation transfer to eventual positivity (raw W is zero at1), and export
source788 ellStar*V→∞ explicitly. The review's two absence comments are false:
pgf_eq_ellStar and ellStar_tendsto_zero already exist in ScaleBridges/ScaleLimits
and were reviewed; do not reopen them. The specific Abelian argument is now
reviewed, while the general cited BGT theorem is not claimed.

Real tail thresholds and arbitrary quantiles still need floor/ceil identities;
the printed integer $a_n+2$ shorthand must not be used at arbitrary real
$a_n$. Full `lem:equiv`, `rk:anbn`, quantile compatibility and C01/C08 conclusions
remain open. No final Cauchy theorem is complete.

All bypassed source arguments, full almost-sure longest-run law, word multinomial
count/example 60 and other inventory obligations remain in scope. See HANDOVER
for frozen inputs and next ownership. Build counts are not completion percentages.

## Claude campaign — 6 November 2026 (active)

Coordinator: Claude Code (Opus 5.5) with the installed `lean-orchestrator`
Claude profile, local-default column (4-core iMac): up to 4 Sonnet subagents,
3 Codex workers (routine: Kimi K3.1 Pro `high` via Open Math OS; hard: GPT 6.1
Sol `medium`; research: GPT 6 Astra `high`), one heavy compilation at a time.
Workers run in Git worktrees (the project became a local Git repository on
6 November 2026; nothing is pushed). Authorizations relied on: AGENTS.md
"Authorization for Codex workers" (OpenAI) and the user's standing Open Math OS
authorization in `~/.claude/CLAUDE.md`; manuscript passages are not sent to
Open Math OS workers.

**Registered campaign holes** (files outside the root import closure; each
`sorry` is filled only by `exact` of a proved provider theorem):

| File | Declarations | Early review |
| --- | --- | --- |
| `Cauchy/KeyScaleStatements.lean` | `key_lem_equiv`, `key_rk_anbn`, `key_lem_cvproba`, `key_lem_cvproba_step`, `key_scale_orders` | PASS-with-notes, `docs/source-reviews/cauchy-key-statements-early-review.md` |
| `Cauchy/KeyMainStatements.lean` | `key_thm_heightCauchy`, `key_cor_width`, `key_cor_hw` | same review |
| `Optimality/KeyStochasticOrder.lean` | `key_thm_stochastic_order` | PASS, `docs/source-reviews/stochastic-order-early-review.md` |

Source-facing definitions: `Cauchy/ScaleSequences.lean` (quantiles for both
$X$ and $Y$, centering $b_n$, width scale, height scale $h_n$) and
`Optimality/StochasticOrderDefs.lean`. **Key statements approved** on 6 November 2026: the user approved them conditionally on an
Astra Ultra review, which returned `OVERALL: APPROVE` for all 11 declarations
(`docs/source-reviews/astra-ultra-key-statements-approval.md`).

Integrated this campaign (focused builds exit 0, no `sorry`): ScaleComparison
($V/W\to1$, $V$ slowly varying, monotone/continuous, $\ell_\star V\to\infty$),
IntegralRatio, RapidVariation, HeightThreshold (core of `lem:cvproba`),
RealTail, Quantile, Centering ($b_n\sim nT(a_n)$, $b_n\to\infty$).

Settings record (one line per worker attempt; model/effort confirmed from
`settings.json`):

| Task | Role | Model, effort (confirmed) | Outcome |
| --- | --- | --- | --- |
| scalecmp | routine | Kimi K3.1 Pro, high | 6/6 proved, merged |
| cvcore | routine | Kimi K3.1 Pro, high | 2/2 proved, merged |
| realtail | routine | Kimi K3.1 Pro, high | 13/13 proved, merged |
| centering | routine | Kimi K3.1 Pro, high | 5/5 proved, merged |
| key-statement audits (2) | review | Claude Sonnet subagent | PASS(-with-notes) |
| keyseal | routine | Kimi K3.1 Pro, high | 5/5 providers, sealed |
| tailratio, maxlaw (3 attempts), dtvloc, forestlaw, corhw, propW, multinomial, longrun (2) | routine | Kimi K3.1 Pro, high | all proved, merged |
| stochorder (2 attempts) | hard | GPT 6.1 Sol, medium then high | AD22 Thm 9 proved, sealed |
| fourier, localbridge, forest (3 attempts) | hard | GPT 6.1 Sol, medium (forest resume high) | proved, merged |
| research-cauchy | research | GPT 6 Astra, high, read-only | blueprint; Opus audit: safe |
| explaw, progeny, deletion (2), width, height | Sonnet worker | Claude Sonnet subagent | proved, merged |
| seal re-audits (6) | review | Claude Sonnet subagent | all PASS |

Interruption: a coordinator restart (user reconnect) killed three Codex attempts and one
Sonnet attempt (exit 143 / auth expiry); all resumed from their worktrees without loss.
**Status at 6 November 2026 evening: all 23 named results proved, sealed and re-audited.**


## Execution decision

Start with finite tree geometry and genuine size conditioning, then prove the
universal width bound. Continue with the universal height bound through the
Foata–Fuchs bijection. Develop optimality and Cauchy asymptotics as separate
branches sharing this foundation. Do not start by trying to formalize the
entire Cauchy process library.

The source has 23 theorem/proposition/lemma/corollary environments and two
numbered remarks, together with substantial unnamed mathematics. Some printed
claims are false as written; others have proof gaps that appear repairable.
Literal proof of every printed assertion is therefore not an achievable
completion criterion. Preserve each original obligation and its resolution:
proved as stated, proved after an explicitly recorded correction, or unresolved.
Corrected coverage must be advertised as such. A build cannot settle this issue.

Use lower effort for a bounded implementation task once its definitions,
statement, and route are settled. The tasks marked **design/review** below need
another focused high-effort pass before sustained implementation; this roadmap
does not turn substantial probability theory into routine tactic work.

## Fixed conventions and public interface

These are the preferred design choices. Their implementation and an independent
review of the resulting elaborated definitions are the first milestone.

1. **Finite plane trees.** Use a project-owned public definition
   `CriticalTrees.PlaneTree := WType (fun n : ℕ => Fin n)`. This is the same
   underlying carrier as the local BGW development, depends only on Mathlib,
   and represents ordered children without a separate finiteness proof.
   Provide `node`, `children`, and structural recursion. The singleton has
   size 1 and height 0. Addresses are zero-based lists; prove the translation
   to the paper's one-based Neveu addresses once.
2. **Observables.** Enumerate vertex occurrences, including repeated isomorphic
   child subtrees. Set height to the maximum address length, generation size
   to the number of addresses of a given length, width to the maximum generation
   size, and maximum degree to the maximum number of children. Use finite
   maxima; the root ensures their indexing sets are nonempty. A tree with one
   vertex has width 1 and maximum degree 0. Define empty-forest height as 0.
3. **Offspring law and conditioning.** Use a probability mass function on ℕ;
   criticality means a finite first moment equal to 1. Define the finite-tree
   atomic weight as the product of offspring masses over vertices. Define its
   size-$n$ mass $Z_\mu(n)$ and normalized size-$n$ measure. Prove finiteness of
   each size fiber and normalization when $Z_\mu(n)>0$. Inadmissible sizes may
   give the canonical zero measure, but must never be treated as probability
   laws. Prove correspondence to the constructed Bienaymé process in the
   Solution before claiming paper semantics.
4. **Admissible limits.** Use the filter
   `Filter.atTop ⊓ Filter.principal {n | 0 < n ∧ 0 < Z μ n}` on ℕ. State
   convergence in probability by the vanishing probabilities of deviation
   events under the size-$n$ law. This accommodates changing probability spaces
   and avoids an arbitrary coupling of all conditioned trees. Prove admissible
   sizes are unbounded for nondegenerate critical laws. Explicitly account for
   $\mu=\delta_1$, which has no admissible finite sizes; do not silently add a
   nondegeneracy hypothesis to the source theorem.
5. **Walks and tails.** Use integer increments $X=Y-1$, include both endpoints
   of each length-$n$ walk, and distinguish queue length $W_i+1$ from $W_i$.
   Define real-threshold height tails by events $\{H\ge x\}$; use ceilings and
   floors explicitly when moving to integer-indexed survival recurrences.
6. **Cauchy scales.** Distinguish the introduction's $Y$-tail quantiles from
   the walk's $X$-tail quantiles. Prove their asymptotic compatibility, including
   the bounded shifts and strict versus non-strict thresholds. Define $h_n$
   by the paper's actual integral; an asymptotically equivalent quantity needs
   a theorem. This is the asymmetric index-one stable regime, not Mathlib's
   symmetric location-scale Cauchy distribution.
7. **Slow variation.** State the domain, eventual positivity, measurability and
   local integrability required by each analytic theorem. Do not silently
   strengthen the paper to monotone $L$. The decreasing tail expectation and
   PGF-derived $\ell_\star$ can supply monotone representatives where justified.
8. **Optimality witnesses.** One offspring law must satisfy both main limsup
   conclusions for a given $f\to\infty$. Keep quantifiers in this order. Record
   the common subsequence produced by the construction; do not prove two
   unrelated existence statements.

Recommended module families are `CriticalTrees/Tree`, `Law`, `Walk`, `Universal`,
`Optimality`, `Cauchy`, and `Examples`. Keep the shared semantic definitions
small and separate from proof modules. Do not create a large collection of
placeholder theorem declarations or assumption bundles.

## Historical initial assignments for lower-effort sessions

Each assignment is a coherent task, not a promise that all its lemmas take one
turn. Split further at a named declaration if needed. These are proposed
contracts, not already elaborated or independently certified Lean statements.

**F01 — carrier and finite vertices.** Own `Tree/Basic.lean` and
`Tree/Vertices.lean`. Inspect the exact BGW carrier and its `vertices` recursion;
reuse or adapt with provenance. Export `children_node`, `node_children`,
`vertices_leaf`, `length_vertices`, `nodup_vertices`, and root membership.
Define size and prove `0 < size t`. Ensure sibling copies have distinct
addresses. Exit: focused build, root/leaf examples, and independent review of
the public carrier/address correspondence. This is the first executable task.

**F02 — height, generations, width.** Requires F01 and its interface review.
Own `Tree/Geometry.lean`. Export height 0 and width 1 for the leaf,
`generationSize t 0 = 1`, generation size zero above height,
`height t < size t`, `1 ≤ width t`, `width t ≤ size t`, and
`maxDegree t ≤ width t`. Derive maximum degree by counting distinct children
in the next generation. Do not use the erroneous source BFS bound here.
Exit: focused build and batched axiom checks; ordinary helper proofs need no
separate approval. A star family is a useful regression example.

**F03 — corrected BFS queue geometry.** Requires F01–F02. Own
`Tree/BreadthFirst.lean`. Define breadth-first order and the queue invariant
with initial queue length 1. Prove generation-boundary queue counts, the
recurrence $W_{i+1}=W_i+d_i-1$, endpoint $W_n=-1$, nonnegativity before the
endpoint, and the source-corrected bound

$$
\Delta(t)\le \operatorname{Width}(t)
\le 1+\max_{0\le i<|t|}W_i^{\mathrm{bfs}}(t).
$$

Split the queue invariant and the width consequence into successive tasks if
needed. Exit: independent source review of the corrected bound, focused build,
and axiom report. Record the correction to source `eq:width`; it is not literal
verification of that printed inequality.

## Work packages and dependency order

“Bounded” means the package has a settled route after its prerequisites pass.
“Design/review” means it must first yield precise reviewed statements and
smaller implementation tasks. Every package retains the source obligations
listed in the coverage report, even if an alternative route bypasses them.

| ID | Prerequisites | Deliverable and source obligation | Effort / exit evidence |
| --- | --- | --- | --- |
| F01–F03 | As above | Finite geometry and corrected BFS queue API, §2 | Bounded, with interface review |
| F04 | F01–F02 | Atomic weights, finite size fibers, $Z_\mu(n)$, normalized finite size law, admissibility definition | Design/review; finite-fiber normalization first; actual Bienaymé correspondence belongs to F05 |
| F05 | F01, F03–F04 | DFS coding/inverse, cycle lemma, correct Vervaat rotation, constructed Bienaymé correspondence, product/bridge/excursion laws, degree multiset law; `prop:GWRW`, `rk:degrees` | Adapt audited BGW code; prove BFS transport as well as DFS; inspect exact imported closure |
| U01 | F04–F05 | `lem:probtree`: subexponential lower bound for admissible size/bridge probabilities | Design/review; separate bounded truncation, exponential tilting and lattice estimates; no finite-variance assumption on original law |
| U02 | U01 | `lem:nomasshighdegrees`: conditional high-degree mass vanishes | Bounded: finite truncation, binomial concentration, union bound, conditioning denominator |
| U03 | U01, F05 | `prop:width_bound`: exponential conditional bridge maximum bound | Bounded after truncation/independence interface; uniform over every time index |
| U04 | F03, F05, U03 | `cor:width_bound` and width half of `thm:height_critical0` | Bounded; absorb queue +1, use a proved Vervaat range inequality |
| U05 | F01–F02, F04–F05 | Fixed-degree labelled uniform law, `prop:planetrees`, compression, both Foata–Fuchs inverses and path lengths | Design/review; split finite bijection, measure transport, and longest repeat-free path inequality |
| U06 | U02, U05 | Good-index conditional bounds; Bernoulli coupling; logarithmic long runs | Design/review for sampling/coupling, then bounded probability tasks; retain full source longest-run assertion even if using a simpler sufficient bound |
| U07 | U04, U06 | Both halves of universal main theorem with exact admissible filter | Bounded assembly; independent statement and proof-route audit |
| O01 | F04; source correction R4 | Corrected uniform lattice LLT `lem:local` | Design/review: variance bounds, Fourier small/middle/large-frequency regions, uniform constants; ordinary CLT does not suffice |
| O02 | O01 | Exponential tilting on finite support and full uniform ratio `lem:localLDP` | Complete; independent PASS, exact full ratio and positive denominator |
| O03 | F05 | `lem:large_degree_is_large`, with positive denominators and exact cutoff conventions | Bounded probability algebra after a corrected statement review |
| O04 | O02–O03 | `prop:largedegree`: recursively construct one critical law, growing admissible sizes and large degrees | Design/review of recursion invariants, then separate summability/criticality, ratio application, subsequence limit tasks |
| O05 | U05 | Degree-sequence order and `thm:stochastic_order` from AD22 | Substantial external proof input; formalize the exact theorem or import a verified public proof; never assume it as an axiom |
| O06 | U05 | One-hub tree/composition law and largest-part tail estimate | Bounded after exact vertex/edge convention; prove counting before probability |
| O07 | O04 + direct fixed-degree height bound | `thm:critical_short_trees0` for arbitrary divergent $f$ with one common law | Proved/reviewed as `Optimality.critical_short_wide`; O05/O06 and square-root/sublinear source arguments remain unproved |
| C01 | F04 | PGF, tail expectation, $a_n,b_n,\ell_\star,V$, `lem:equiv`, `rk:anbn`, admissible quantiles; Berger's $b_n\sim n\ell_\star(b_n)$ | Interface, eventual admissibility, scalar limits and generic UCT/upper Potter proved/reviewed; integer probability-tail Karamata proved/reviewed; actual first-moment completion PASS; actual ellStar equivalent/regularity proved/integrated/completion PASS; V/W scales, quantiles and Berger relation open |
| C02 | C01, F05 | Centered asymmetric index-one stable limit `eq:cvCauchy` and tightness consequences | Major external development; state exact normalization and Laplace transform before proof |
| C03 | C01–C02, F05 | KR19 total-variation approximation `thm:dTVLoc` | Major external development; candidate-tree construction and both exploration orders must be covered |
| C04 | C01–C03 | KR19 functional convergence `prop:W`, largest jump/maximum consequences, depth-of-condensation estimate | Design/review of Skorokhod topology, extrema continuity and cited KR19 depth theorem |
| C05 | F01–F05 | Deterministic marked-jump forest decomposition and corrected height sandwich | Design/review; mark appended jump first; stochastic identification with the unique maximum is a C10 task requiring C03–C04 |
| C06 | C01, F04–F05 | Actual survival recurrence, PGF tail expansion, `lem:1` | Source lem1 local export and scale identities proved/reviewed; separate actual height semantics; derivative route bypassed; full H packaging/slow variation open |
| C07 | C06 | Inverse of $V_\star$, corrected proof of `lem:2`, `lem:3` | Inverse bridge and exact local lem2/lem3 exports proved/integrated/completion PASS; n≥1 correction and endpoint term explicit; full H/regular-variation obligations retained |
| C08 | C01, C07 | `lem:cvproba`: two survival thresholds | Design/review of rapid variation and corrected epsilon/rounding argument |
| C09 | C08, F04–F05 | `eq:hforest`: iid forest maximum; random-length sandwich | Bounded probability task; establish independence and exact tail-event identities |
| C10 | C01, C03–C05, C09 | Cauchy width and height main theorem, including side forests and depth | Design/review of dependent-block bound and symmetry, then assembly/audit |
| C11 | C01, C10 | `cor:hw`, deterministic $b_nV(b_n)=O(n\log n)$, compatibility with universal theorem | Bounded after proved monotonicity/regular-variation comparisons |
| C12 | C01 | All three examples, quantile independence, endpoint sensitivity, polynomial expansion | First two split into bounded calculus tasks; third is blocked on source correction R7 |
| X01 | Applicable APIs | Historical/cited assertions, remaining prose and proof claims, §6 equivalence assertions | Extract exact claims by source group; retain open questions as questions, not theorem obligations |
| P01 | F04 and reviewed main interfaces | Minimal public Challenge design, import-closure check, Comparator pilot | Design/review early; no proof-hole authorization inferred from preparation |
| P02 | Completed advertised exports | GitHub candidate, clean reproduction, axiom/Comparator evidence, final coverage reconciliation | Publication preparation only; no full Palomar preflight or registry actions |

There is no dependence of the universal branch on the Cauchy branch. O05 remains
an external obstacle for the paper's retained proof route, but the exact O07
headline is now proved by direct parent-path counting without O05/O06. C08–C09
can progress without C03–C04; the final Cauchy assembly cannot.

If O02's full uniform statement stalls, first prove the separated-gap estimate
actually needed by O04, where $(r-s)m=n_k-1$ grows. Keep the full printed lemma
open. Likewise a disjoint-block lower bound for Bernoulli runs can suffice for
U07, while the source's stronger almost-sure longest-run limit remains an X01
obligation. These are explicit proof-route choices, not reductions in scope.

## Reuse policy and concrete search anchors

Inspect these local files before reproving their mathematics:

- `../BGW-formalization/BGW/Tree.lean` and `Tree/Vertices.lean`: public carrier,
  `equivChildren`, structural recursion, `length_vertices`, `nodup_vertices`,
  `generationSize_zero`.
- `Tree/CycleLemma.lean`: `exists_unique_rotate_isTreeExcursion`, `shiftEquiv`,
  `natCast_mul_tsum_weight_size`.
- `LocallyFinite/SizeConditioning.lean`: `bienaymeLaw_sizeEvent`,
  `isProbabilityMeasure_cond_sizeEvent`, `cond_sizeEvent_singleton`, and
  `cond_sizeEvent_eq_zero`. `WalkLaw.lean`, `ExcursionLaw.lean`, and
  `BridgeLaw.lean` provide constructed law correspondence.
- `../arXiv-2503.07530v2/SubcriticalCauchy/BienaymeHeight.lean`: finite height
  and survival-event bridge. `ForestBounds.lean`: elementary product/exponential
  bounds; still prove their identification with the relevant independent events.
- Pinned Mathlib: `Probability/ConditionalProbability.lean`,
  `Probability/StrongLaw.lean`, `Probability/Moments/SubGaussian.lean`, and
  `Probability/Moments/MGFAnalytic.lean`. Search actual declarations, including
  `hasSubgaussianMGF_of_mem_Icc` and finite independent-sum bounds.

The BGW checkout has untracked additions above commit
`d818312f05742621cf0c5b76fca124c93ff1572e`; that commit alone does not contain the
surveyed development. Before adopting it, select a complete, provenance-preserving
snapshot, inspect exact statements and proof bodies, compile the selected closure,
and check axioms. Do not modify or clean neighboring work. Prefer a small audited
vendored dependency or a complete public pinned commit. Source inspection is
candidate-reuse evidence only.

BGW's `StableDomain` and scalar local limit API require $1<\alpha\le2$ and do
not solve C02. Its regular-variation toolkit assumes monotone positive sequences
and does not automatically supply all boundary-index analytic facts for C01.
Mathlib's `Cauchy.lean` also does not supply C02. No matching Foata–Fuchs or
Nagaev–Wachtel API was located by the initial targeted searches.

## Session contract and review cadence

Choose the earliest ready task, normally F01. Read only its source region,
relevant skills, exact prerequisite statements, and affected findings in the
report. For a large design/review package, first produce a short ordered list
of concrete declarations and one next implementation task; do not start a
monolithic file or add its missing conclusions as assumptions.

Each handoff should contain the target/source IDs, owned paths, exact changed
exports, prerequisites actually used, commands/results, axiom output, review
status, and the next unfinished declaration. Record this in the coverage report
at a coherent milestone. A failed attempt should preserve the precise goal and
useful discoveries, not an unbounded transcript.

Before substantial work using a shared mathematical interface, obtain one
independent statement-fidelity review of its elaborated declarations and semantic
definitions. Batch related declarations. No extra user approval is needed for
ordinary faithful implementation. Routine internal helpers require focused
validation, not separate audits. Recheck affected statements after semantic
changes; after proof changes, recheck affected proof correspondence. Reconcile
the complete inventory after a source/scope change and before completion.

Run one active project build at a time. Use `lake build CriticalTrees.Module`
for a focused target, then the relevant consumers and `lake build` at milestones.
Batch `#print axioms` in a temporary probe with current imports. Do not use
`lake clean`, change the pinned toolchain, or remove dependency caches. Do not
commit exploratory holes. Source definitions and proof bodies must be genuine;
conditional helper lemmas count only as helpers until all premises are supplied.

Promote a task to a focused high-effort design session when its obstruction is
a source error, an unconstructed probabilistic object, an unproved equivalence,
missing external mathematics, or a changed shared interface. Keep independent
ready tasks moving. Do not repeatedly try tactics against an unsettled target.

## GitHub and Palomar-compatible preparation

Use `lean-publication` when preparing interfaces or the final artifact. The live
policy was checked on 1 November 2026; recheck it when finalizing the candidate.
Lean 4.35.0 meets the currently listed minimum 4.35.0-rc2, with matching Mathlib.
See the [official toolchains](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/toolchains.json).

Keep the public mathematical interface based on compact definitions whose
transitive imports meet the Challenge allowlist. Project-specific BGW imports
cannot enter that closure; neither can an arbitrary project `Definitions.lean`
import. Keep the small required definitions inline in the Challenge and expose
matching public definitions in the Solution, with matching names and bodies.
A Solution may bridge the public definitions to a
public pinned BGW development. The same-named public constants and their
definitional meaning must match under Comparator; sharing a carrier alone does
not establish the bridge. See the [submission standard](https://raw.githubusercontent.com/PalomarRegistry/PalomarPolicy/main/CONTRIBUTING.md)
and [Challenge allowlist](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/allowed-challenge-repositories.json).

The current standard limits a Challenge to 1,000 lines/100 KiB and each Lean
source file to 10,000 lines, requires `module`, public reproducible dependencies,
one Lakefile and committed manifest, and excludes source symlinks/submodules and
compiled artifacts outside `.lake`. Allowed proof axioms are `propext`,
`Classical.choice`, and `Quot.sound`; do not use native-evaluation axioms.
These constraints apply to the candidate tree as well as the headline exports.
See the [submission standard](https://raw.githubusercontent.com/PalomarRegistry/PalomarPolicy/main/CONTRIBUTING.md).

At P01, prototype the smallest meaningful comparison on proved deterministic
geometry and estimate the main statement-definition closure. Do not import
proof implementations into Challenge. Any required statement-hole convention
must comply with the project's existing hole policy; preparation alone does
not authorize a new exception. No dummy comparison success counts as a pass
for main results.

At P02, prepare a truthful README, complete result-to-code report, documented
clean-checkout build, Comparator configuration and checked declarations, CI for
build and comparison, truthful linked badges, citation metadata, provenance and
license notices, and actual formalization metadata following the
[official template](https://raw.githubusercontent.com/PalomarRegistry/PalomarTemplate/main/formalization.yaml).
The root project license still needs an actual author choice; skill licenses do
not license the manuscript or new formalization. Ensure every advertised module
is built, inspect all advertised axiom closures, and independently review the
public statements and source correspondence.

Final local preparation may leave publication, full Palomar preflight and
registry actions unperformed. State exactly which checks ran on which candidate.
No GitHub or Palomar verification is established by this roadmap.

## Copy-ready continuation prompt

```text
Work in the development checkout.
Use $lean-workflow, AGENTS.md, ROADMAP.md and FORMALIZATION_REPORT.md.
The source is cauchy_revision.tex (arXiv:2311.06163v2).

Read the current HANDOVER checkpoint and assigned ownership first. Preserve
completed universal/optimality results and their frozen dependencies. Continue
the bounded Cauchy task after its applicable early review; do not restart F01.
Finish the assigned task and required validation before taking another.
Preserve every named and substantive source obligation in the coverage report.
Read the source findings before choosing exact statements; do not prove a
known false printed formula or silently weaken it. Record corrected variants
and unverified paper arguments explicitly.

Obtain the independent statement review required by lean-statement-audit before
substantial use of a new main/shared interface. Reuse valid scoped reviews.
Search the pinned library and inspect candidate BGW reuse before implementing.
Keep Lean/Mathlib 4.35.0 and use one project build at a time. No new axioms,
unapproved holes, hidden mathematical assumptions, or toolchain upgrades.

At each milestone update exact exports, build/axiom evidence, paper proof
correspondence, unresolved obligations and the next concrete task. Escalate
unresolved design/review gateways with a precise target and useful findings;
continue independent ready work. Preserve the eventual GitHub/Palomar artifact
constraints. Publication, full Palomar preflight and registry actions are not
part of this execution task.
```


## Historical optimality dependency checkpoints

The following snapshots are historical. Their local "next", "current" and
"open" statements are superseded by the current execution checkpoint above.

### O01/O03 dependency snapshot

O03 corrected ratio and O01 corrected uniform LLT are complete and independently
reviewed. Next prove the actual finite tilting family and O02's full ratio bound,
including bounded integer gaps. The source's normalization/cutoff errors and
bypassed Petrov argument remain explicit obligations. A proposed simplification
for bounded gaps is to use the same midpoint tilt for both masses, so the same
variance cancels in the relative LLT; this is not yet proved or reviewed.
No optimality main result or Cauchy main result is complete.


### Historical finite-tilt support checkpoint, 3 November 2026

The 3575-job build and 290-export axiom batch pass. O02's full target has early
fidelity PASS (`local-deviation-early-review.txt`); the actual tilted-law interface
has PASS (`unary-tilt-review.txt`). The support now proves actual integer-sum
change of measure, variance calculus, a common finite prescribed-mean tilt bound,
uniform adjacent atoms and raw moments, rate minimization, and the uniform
same-law near-mean ratio tending to one with denominator positivity.
The full O02 theorem is still open. Next finish the coarse two-law near-mean
ratio, then assemble large and bounded integer gaps. The finite upper parameter
is $L=1/\nu_j+1$ for a fixed positive higher atom, avoiding the source's asymptotic
max-support argument. Retain that bypassed argument and all R5 obligations.


### Historical O02 completion checkpoint

O02 full completion PASS; current integrated build3586jobs/307axiomexports.
The main optimality branch now starts O04. `verification/SparseCriticalTarget.lean`
elaborates the exact strict-event admissible-filter limsup and a stronger actual
critical-law/subsequence witness. Independent early review is next. First ordinary
helper: countable iid integer-map transport; do not change completed O02 files.
