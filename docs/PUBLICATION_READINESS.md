# Publication readiness — 6 November 2026

## Intended publication

- GitHub repository: `igor-kortchemski/critical-trees-height-width` (proposed;
  authenticated GitHub login confirmed; lookup returned 404).
- Palomar title: **Critical trees are neither too short nor too fat**.
- Registry configuration: `comparator.json`; metadata: `formalization.yaml`.
- Scope: five headline mathematical results and four supporting targets in the
  Comparator interface. The repository additionally records all 23 named paper
  results and both numbered remarks as proved, with documented corrections.
  Remaining unnamed assertions stay explicit in FORMALIZATION_REPORT.md.

This is a curated publication snapshot exported from development, initially
committed as `7e854e0dc3a400c5e14cc9a5c4ce1631ad6ee3bd`. At this readiness
review the development revision is
`f6407b59b6d03a4b00d813a1638e975414f9243c`. Every Lean file under
CriticalTrees, Challenge and Solution is byte-identical to that development.
Only publication documentation is being clarified. The source development and
its history are preserved separately; this snapshot does not synchronize itself.
The 25 inventory rows account for 23 named results and two numbered remarks.

## Checks performed in the isolated candidate

- Fresh `lake build`: passed, 4433 jobs. All three default targets are built:
  CriticalTrees, Challenge and Solution.
- Fresh `lake env lean scripts/MainResultsAxioms.lean`: passed. The log validator
  confirms exactly 32 distinct queried declarations, with no extra names and
  only `propext`, `Classical.choice`, `Quot.sound`.
- Source scanner: passed, 552 Lean files. Largest file: 768 physical lines;
  Challenge/MainResults.lean: 384 lines and 14911 bytes. No forbidden constructs
  or proof holes outside Challenge. Nine deliberate Challenge target holes
  are required statement artifacts and are excluded from Solution hole counts.
- Root and comparator/mainresults.json configurations are identical and select
  nine targets. The Challenge imports Mathlib; the Solution imports development
  and does not import Challenge. The transitive comparison is checked by the
  local diagnostic described below.
- Snapshot scan: about 4.3 MB of tracked files; no submodules, manuscript/PDFs,
  compiled artifacts or Lean symlinks. No credential matching the targeted
  private-key/GitHub/OpenAI/Anthropic token patterns was detected. Three
  machine-specific path references in prose were made portable.
- Existing independent statement and sealing reviews were read and reused,
  including the Astra review of all eleven key statements. This readiness
  inspection does not claim a new full independent audit of every proof.
- Fresh local Comparator diagnostic: passed, exit 0, including declaration
  export, comparison of all nine targets and reachable constants, allowed-axiom
  checking, and replay with leanchecker. Evidence is in
  verification/readiness-2026-11-06/. This is a macOS diagnostic, not the official
  Linux sandbox or full Palomar report. The SHA fields in the result refer to
  exported declaration streams, not SHA hashes of Lean source files.

Fresh build and axiom evidence: `verification/readiness-2026-11-06/`.
The old 3 November checkpoint in ROADMAP/HANDOVER and report prose has been
labelled as historical; it must not override current named coverage. None of
these documentation changes alters Lean declarations or proof bodies.

## Palomar policy checked

The live submission protocol and current repository policy were read on
6 November 2026. Lean v4.35.0 meets the published minimum v4.35.0-rc2;
Mathlib release tags and their pinned manifest closure are admitted. This
project retains Mathlib v4.35.0 at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The prepared full workflow pins
PalomarSubmission to `14aa8d6b3c2f14a8540605e37144560b9a00e7e7` both in
its uses reference and pipeline_commit, with mode full and
execution_profile palomar-standard-v1. No toolchain upgrade is needed.

Sources: [submission protocol](https://submit.palomar-registry.org/llms.txt),
[policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
[toolchain minimum](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/toolchains.json),
[Challenge dependencies](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/allowed-challenge-repositories.json).

## Remaining publication stages

1. Publish the reviewed candidate to the intended public GitHub repository.
2. Run the CI and official Linux Comparator workflow on its exact public commit.
3. Run palomar.yml in full mode and inspect mechanical-report.json, including
   candidate identity, paths, Lean and NanoDa results. It must say status pass.
4. Before intake, present that exact repository, immutable commit,
   comparator.json and the relationship claim (Igor Kortchemski is a coauthor
   and responsible maintainer). The live agent protocol requires the user's
   agreement to these concrete intake details. A name alone does not supply
   the final commit or that agreement.
5. Submit, read the returned editorial review, and obtain the user's separate
   registration decision tied to its review_sha256.

No GitHub publication, official Linux verification, full Palomar preflight,
intake or registration has been performed by this readiness review. The
candidate can be prepared for GitHub while Palomar verification remains pending;
local build and diagnostic success cannot substitute for that verification.


## Publication execution

After this readiness review, the maintainer explicitly requested GitHub
publication and full mechanical preflight. The repository name, title and
scope above are retained. README workflow links and a citation file were
added for publication; all Lean files and verification configuration remain
unchanged. Preflight will bind the exact public commit of this prepared tree.


## Provenance clarification — 6 November 2026

The structured metadata now identifies the substantive BGW predecessor at
https://github.com/igor-kortchemski/Bienayme-Galton-Watson-Trees, with relationship
adapts and the exact adapted scope. THIRD_PARTY_NOTICES.md remains the record
of original file hashes, including local uncommitted source; no Git revision
is invented for that working snapshot. Its introduction links the same public
repository. Proof sources, Challenge/Solution, Comparator configuration,
toolchain and dependencies are unchanged. The replacement public commit needs
its own complete mechanical preflight before a replacement registry submission.
