# Third-Party Notices

This repository depends on **zero external Lean libraries** (no Mathlib, no Batteries, no Aesop) and uses only standard Lean 4.35.0 core (`Init`) plus standard open-source verification and typesetting tools:

1. **Lean 4 (`v4.35.0`)** — Apache License 2.0 (`https://github.com/leanprover/lean4`).
2. **Independent Lean Kernels (external verifier binaries used during audit):**
   - `leanchecker` / `leanchecker-paranoid` — Apache License 2.0 (`https://github.com/leanprover/lean4checker`).
   - `lean4export` — Apache License 2.0 (`https://github.com/leanprover/lean4export`).
   - `con-leche` / `con-ron` — Rust independent Lean 4 kernel verifiers.
   - `nanoda_bin` — Rust independent Lean 4 kernel (`https://github.com/ammkrn/nanoda_lib`).
   - `lean4lean` — Lean-in-Lean typechecker (`https://github.com/digama0/lean4lean`; note local binary ABI mismatch documented in `LIMITATIONS.md`).
3. **Python Scientific & Testing Stack (optional for figures/pytest; oracle runs on Python 3 stdlib):**
   - Python 3 (`PSF License`), `pytest` (`MIT`), `numpy` (`BSD-3-Clause`), `matplotlib` (`PSF-based`), `Pillow` (`HPND`).
4. **Tectonic TeX Engine** — MIT License (`https://tectonic-typesetting.github.io/`), with standard TeX Live / AMS-LaTeX (`amsart`, `amsplain`, `booktabs`, `longtable`, `hyperref`) macros.

All original Lean 4 code, scripts, tests, and manuscript materials are copyright 2026 Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`).
