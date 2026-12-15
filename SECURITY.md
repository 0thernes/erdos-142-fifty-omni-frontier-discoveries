# Security Policy

## Scope
This repository contains pure mathematical formalizations (Lean 4), local exact-arithmetic Python verification scripts, and LaTeX source files. It does not run a network service, process user credentials, or collect personal data.

## Threat Model for Formal Mathematical Artifacts
The primary integrity risks for a formal verification repository are:
1. **Unverified axioms / proof smuggling** (`sorry`, custom `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `autoImplicit` vacuity). Mitigated by `VerifyAxioms.lean`, `AdversarialTests.lean`, `NonVacuity.lean`, static hygiene tests in `tests/test_50_discoveries.py`, and independent 5-kernel verification (`nanoda_bin` with `unpermitted_axiom_hard_error: true`).
2. **Statement-vs-prose mismatch (formalization loopholes).** Mitigated by `Challenge.lean` separation, `STATEMENT_FIDELITY.md`, and independent Python oracle cross-checks.
3. **Artifact tampering after publication.** Mitigated by `CHECKSUMS.sha256` and reproducible builds documented in `REPLICATION.md`.

## Reporting a Vulnerability or Soundness Defect
If you find a soundness flaw, formalization loophole, checksum mismatch, or script security issue, please report it directly to:
- **Email:** `0_0@0thernes.art`
- **Maintainer:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)

Please include the file path, Lean/Python command, and minimal reproduction steps. Soundness bugs and formalization loopholes are treated as highest-priority defects and will be publicly disclosed in `CHANGELOG.md` and `LIMITATIONS.md` once verified.
