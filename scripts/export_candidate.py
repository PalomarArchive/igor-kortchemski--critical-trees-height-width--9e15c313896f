#!/usr/bin/env python3
"""Export an isolated public candidate tree from the development tree (read-only on the source).

Usage: scripts/export_candidate.py DEST
Copies an explicit allowlist: the Lake project files, the `CriticalTrees` library, the Challenge and
Solution modules, comparator configurations, scripts, workflows, documentation, verification
evidence and notices. Not copied: the manuscript source and figure PDFs (the paper is cited by its
arXiv page), agent tooling and instructions (`.agents`, `.claude`, `.orchestration`, `AGENTS.md`,
`CLAUDE.md`), `.lake`, `.git`. Writes `MANIFEST.sha256` (SHA-256 of every copied file). Nothing is
removed or modified in the development tree.
"""
import hashlib, os, re, shutil, sys

src = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
dest = os.path.abspath(sys.argv[1])
if os.path.exists(dest):
    sys.exit(f"refusing to overwrite existing {dest}")

IGNORE = shutil.ignore_patterns(".DS_Store", "*.bak", "__pycache__", "*.ndjson", "._*")

def copy(rel):
    s, d = os.path.join(src, rel), os.path.join(dest, rel)
    if not os.path.exists(s):
        return
    os.makedirs(os.path.dirname(d), exist_ok=True)
    if os.path.isdir(s):
        shutil.copytree(s, d, ignore=IGNORE)
    else:
        shutil.copy2(s, d)

for f in ["lakefile.toml", "lean-toolchain", "lake-manifest.json", "LICENSE", "README.md",
          "FORMALIZATION_REPORT.md", "THIRD_PARTY_NOTICES.md", "ROADMAP.md", "HANDOVER.md",
          "ORCHESTRATION_RECOMMENDATIONS.md", "formalization.yaml", "comparator.json",
          "CriticalTrees.lean", "Challenge.lean", "Solution.lean", ".gitignore"]:
    copy(f)
for d in ["CriticalTrees", "Challenge", "Solution", "comparator", "scripts", ".github", "docs",
          "verification", "LICENSES"]:
    copy(d)

# Refuse to export the manuscript or non-module Lean files.
problems = []
for root, dirs, fs in os.walk(dest):
    for f in fs:
        p = os.path.join(root, f)
        rel = os.path.relpath(p, dest)
        if f.endswith((".tex", ".pdf")):
            problems.append(f"manuscript/figure file exported: {rel}")
        if f.endswith(".lean") and f != "lakefile.lean":
            text = open(p, encoding="utf-8").read()
            head = re.sub(r"\A(\s*(--[^\n]*\n|/-(?!-).*?-/))*\s*", "", text, flags=re.S)
            if not head.startswith("module"):
                problems.append(f"non-module Lean file: {rel}")
if problems:
    shutil.rmtree(dest)
    sys.exit("export refused:\n" + "\n".join(problems))

lines = []
for root, dirs, fs in os.walk(dest):
    dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git"))
    for f in sorted(fs):
        if f == "MANIFEST.sha256":
            continue
        p = os.path.join(root, f)
        with open(p, "rb") as fh:
            lines.append(f"{hashlib.sha256(fh.read()).hexdigest()}  {os.path.relpath(p, dest)}")
with open(os.path.join(dest, "MANIFEST.sha256"), "w") as fh:
    fh.write("\n".join(sorted(lines, key=lambda l: l.split("  ", 1)[1])) + "\n")
print("exported to", dest, f"({len(lines)} files, MANIFEST.sha256 written)")
