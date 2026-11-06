# Critical trees are neither too short nor too fat

[![CI](https://github.com/igor-kortchemski/critical-trees-height-width/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/critical-trees-height-width/actions/workflows/ci.yml)
[![Comparator](https://github.com/igor-kortchemski/critical-trees-height-width/actions/workflows/palomar.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/critical-trees-height-width/actions/workflows/palomar.yml)

The Comparator badge shows the full Palomar mechanical preflight, including
sandboxed comparison and independent kernel checks; it is separate from CI.
Its current outcome is available at the linked workflow.

Lean 4 formalization of [*Critical trees are neither too short nor too fat*](https://arxiv.org/abs/2311.06163)
by Louigi Addario-Berry, Serte Donderwinkel and Igor Kortchemski. The manuscript is not
redistributed here; the arXiv page identifies it (version v2 was formalized).

**All 23 named results of the paper (its theorem, proposition, lemma and corollary environments),
and both numbered remarks, are proved**, with no `sorry` and only the axioms `propext`, `Classical.choice` and
`Quot.sound`. Several printed statements needed explicit corrections; each is recorded
(findings R1–R14) and the corrected statement is the one proved. The
[formalization report](FORMALIZATION_REPORT.md) maps every result of the paper to its Lean
declaration, documents the proof routes that differ from the paper, and lists the few unnamed
background assertions that remain open (none of them is used by a proved result).

## Main results

| Paper | Lean declaration | Content |
| --- | --- | --- |
| `thm:height_critical0` | `CriticalTrees.Universal.critical_height_width` | For every critical offspring law, $\mathrm{Height}(T_n)/\log n\to\infty$ and $\mathrm{Width}(T_n)/n\to0$ in probability, along admissible sizes |
| `thm:critical_short_trees0` | `CriticalTrees.Optimality.critical_short_wide` | For every $f\to\infty$, one critical law has $\limsup P(\mathrm{Height}<f(n)\log n)=1$ and $\limsup P(\mathrm{Width}>n/f(n))=1$ |
| `thm:heightCauchy0` | `CriticalTrees.Cauchy.cauchy_height_width` | Under $\mu_n=L(n)/n^2$ (local Cauchy): $\mathrm{Height}/h_n\to1$ and $\mathrm{Width}/(n\mathbb E[Y\mathbf 1_{Y\ge a_n}])\to1$ in probability |
| `cor:hw` | `CriticalTrees.Cauchy.cauchy_height_mul_width` | Under the same hypothesis, $\mathrm{Height}\cdot\mathrm{Width}=O_{\mathbb P}(n\log n)$ |
| AD22, Thm 9 (`thm:stochastic_order`) | `CriticalTrees.Optimality.stochastic_order_height` | More skewed degree sequences give stochastically shorter uniform labelled trees |

They are collected in [CriticalTrees/MainResults.lean](CriticalTrees/MainResults.lean). The
remaining named results (`lem:equiv`, `rk:anbn`, `lem:cvproba`, `thm:dTVLoc`, `prop:W`,
`cor:width`, `prop:GWRW`, `rk:degrees`, and the lemmas of the universal and optimality sections)
are listed with their declarations in the report.

## Palomar interface

[`Challenge/MainResults.lean`](Challenge/MainResults.lean) states the main results with only
Mathlib imports, reproducing every definition they use; [`Solution/MainResults.lean`](Solution/MainResults.lean)
imports the development. [`comparator.json`](comparator.json) lists the compared declarations and
[`formalization.yaml`](formalization.yaml) is the registry metadata. The official sandboxed
Comparator runs on Linux ([comparator.yml](.github/workflows/comparator.yml)); a local diagnostic
is available with `python3 scripts/verification.py compare comparator.json OUT`.

## Build

Lean and Mathlib are pinned to `v4.35.0` (Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`).

Install [Lean and its editor support](https://leanprover-community.github.io/install/project.html),
then clone the repository and open its folder in VS Code:

```sh
git clone https://github.com/igor-kortchemski/critical-trees-height-width.git
cd critical-trees-height-width
lake exe cache get
lake build
lake env lean scripts/MainResultsAxioms.lean   # axiom closures of the advertised results
```

## How this was made

The formalization was produced by AI agents under the direction of Igor Kortchemski, a coauthor of
the paper: first Codex-coordinated workers, then a Claude Code coordinator with Claude, GPT and
Kimi workers. Every key statement passed an independent early statement review and, once proved,
an independent sealing re-audit (records in [docs/source-reviews/](docs/source-reviews/)); the exact
key statements were approved by the maintainer after an independent GPT 6 Astra review. No human
line-by-line review of the Lean proofs is claimed. Details are in `formalization.yaml`.

## License

The Lean code is released under the [Apache-2.0](LICENSE) license. Code adapted from earlier
projects is listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). The license does not
cover the manuscript.

## Citation and contributions

Use GitHub's citation panel or [CITATION.cff](CITATION.cff) to cite the
formalization, and identify the commit used. Cite the original paper separately
as arXiv:2311.06163v2. Issues and pull requests are welcome; preserve the pinned
Lean/Mathlib versions and the documented mathematical statements.
