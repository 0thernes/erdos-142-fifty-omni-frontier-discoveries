# Changelog

All notable changes to this formalization and monograph package are documented in this file.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [1.0.0] - 2026-12-14

### Added
- **Zero-Mathlib Lean 4.35.0 Formalization (`lean/`):**
  - `Omni50/Core.lean` plus Parts I–V (`D01`–`D50`), `Challenge.lean` (470 lines, 25,419 bytes), `Solution.lean`, `NonVacuity.lean` (16 constructive witnesses), `AdversarialTests.lean` (12 formal counterexamples), `VerifyAxioms.lean`, and `comparator.json`.
  - 0 `sorry`, 0 custom axioms, 0 `native_decide`/`bv_decide`, 0 `partial def`; 40/50 discoveries strictly in `{propext, Quot.sound}` (with `Solution.D26` strictly `{propext}`), and 50/50 strictly in `{propext, Classical.choice, Quot.sound}`.
- **Independent Multi-Kernel & Tamper Verification (`scripts/`):**
  - `scripts/run_6kernels.py` auditing `Solution`, `NonVacuity`, and `AdversarialTests` across `lean`, `leanchecker-paranoid`, `con-leche`, `con-ron`, and `nanoda_bin` (5/5 ABI-compatible kernels passing), plus explicit R7 ABI diagnostic for the local nightly-ABI `lean4lean.exe`.
  - `scripts/test_tamper.py` verifying 4/4 live tamper rejection (two planted false theorems rejected, `sorryAx` detection, rogue axiom detection).
- **Exact-Arithmetic Oracle & Pytest Suite (`scripts/verify_all_50.py`, `tests/test_50_discoveries.py`):**
  - Exact integer/rational verification of all 50 discoveries (`data/omni50_oracle_results.json`) and 65 automated pytest assertions (regression, negative, property, differential, static Lean hygiene, axiom log integrity, multi-kernel audit receipt).
- **Publication Figures & AMS-LaTeX Monograph (`paper/`, `dist/`):**
  - 4 publication-grade 300-DPI figures (`paper/figures/fig1`–`fig4`), clean-room compiled AMS-LaTeX monograph PDF (`dist/Donahue_2026_Erdos142_Fifty_OmniFrontier_Discoveries.pdf`), and arXiv submission tarball (`dist/arxiv_submission.tar.gz`).
- **Governance, Reproducibility, and Cryptographic Seal:**
  - `CLAIMS.md`, `LIMITATIONS.md`, `STATEMENT_FIDELITY.md`, `REPLICATION.md`, `repo.yaml`, `formalization.yaml`, `CHECKSUMS.sha256`, and informational CI workflow `.github/workflows/ci.yml`.
