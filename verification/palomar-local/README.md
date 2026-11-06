# Local Comparator diagnostic (not the official Palomar check)

`python3 scripts/verification.py compare comparator.json OUT` on macOS, 6 November 2026: `leanexport`
of `Challenge.MainResults` and `Solution.MainResults`, Lake's `compareAt` and `checkAxioms` on the
exports (`scripts/LocalComparatorDiagnostic.lean`), and `leanchecker`. Result: "statements and
reachable constants match", "only permitted axioms" (`compare.log`, `result.json`). This runs
outside the Linux sandbox and is not the official `lake comparator` or a Palomar mechanical report;
the official run is `.github/workflows/comparator.yml` / `palomar.yml` once the repository is public.
