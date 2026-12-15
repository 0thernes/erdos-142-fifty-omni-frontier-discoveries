# AGENTS.md — 50 Omni-Frontier Discoveries for Erdős Problem #142

## Project
Machine-checked Lean 4.35.0 (zero-Mathlib, verified across 5 ABI-compatible independent kernels plus honest R7 diagnostic for the local nightly-ABI `lean4lean.exe`), Python exact-arithmetic computational oracle suite, and AMS-LaTeX monograph certifying 50 distinct mathematical discoveries, structural theorems, obstructions, and upgraded frameworks for Erdős Problem #142.

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, `Independent Researcher, Spokane, WA, USA`)
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **Epistemic Status:** Preprint — not peer reviewed. **Erdős Problem #142 remains OPEN.**

## Commands
- Build Lean 4 proof suite: `cd lean && lake build`
- Audit verbatim axioms: `cd lean && lake env lean VerifyAxioms.lean`
- Run multi-kernel audit (`Solution`, `NonVacuity`, `AdversarialTests`): `python scripts/run_6kernels.py`
- Run live negative tamper test: `python scripts/test_tamper.py`
- Run independent Python 50-discovery oracle & benchmark suite: `python scripts/verify_all_50.py`
- Run pytest verification suite: `python -m pytest tests/test_50_discoveries.py -v`
- Generate publication figures: `python scripts/generate_figures.py`
- Build AMS-LaTeX monograph PDF: `cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates`

## Hard Rules (Build Standard v1.2.0 R1–R8)
- R1–R3: Zero friction; no branch protection, no git hooks, informational CI only, direct to `main`.
- R4: No Copilot instructions, PR templates, or Dependabot auto-PRs.
- R5–R6: Lean single-person rigor; never fabricate numbers, citations, axioms, or test runs.
- R7: Classify every finding as one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
- R8: Owner instruction → Hard Rules R1–R8 → Build Standard / Playbook v1.3 → ecosystem conventions.
