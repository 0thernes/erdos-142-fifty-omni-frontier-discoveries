# Roadmap

This project certifies fifty self-contained, zero-Mathlib Lean 4.35.0 discoveries (`D01`–`D50`) for Erdős Problem #142 while keeping the asymptotic frontier explicitly marked **OPEN**.

## Completed (v1.0.0 — December 14, 2026)
- Zero-Mathlib Lean 4.35.0 formalization of all 50 discoveries (`Solution.D01`–`Solution.D50`), 16 non-vacuity witnesses (`NonVacuity.lean`), and 12 formal adversarial counterexamples (`AdversarialTests.lean`).
- Multi-kernel verification across five ABI-compatible independent Lean 4.35.0 kernels (`lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin`) plus 3/3 live negative tamper tests.
- Exact-arithmetic Python oracle (`scripts/verify_all_50.py`), comprehensive `pytest` suite (`tests/test_50_discoveries.py`), four 300-DPI figures, and 16-page AMS-LaTeX preprint monograph (`dist/`).

## Planned Next Frontiers (v1.1+)
1. **Release-ABI `lean4lean` Re-Audit:** Re-run `lean4lean` as soon as an upstream `v4.35.0` release-ABI build of `lean4lean` (matching release `Init/Prelude.olean` rather than `4.35.0-nightly-2026-09-06`) is published, upgrading multi-kernel assurance from 5/5 ABI-compatible kernels to 6/6.
2. **Exact Higher-$k$ Finite-Field Thresholds (Extending D07):** Machine-check $r_4(\F_5^3)$ and $r_5(\F_7^2)$ exact certificates via $\AGL(1,\F_p)$ orbit compression (D48) and verified SAT/DRAT proof logs.
3. **Full Iterative Kelley--Meka Sifting Formalization (Extending D08 & D29):** Formalize the quantitative almost-periodicity / sifting lemma connecting physical-space convolution (`D08`) and Gowers $U^2$ control (`D29`) inside zero-Mathlib Lean 4.
4. **Higher-Order Avoider--Enforcer Exact Thresholds (Extending D40):** Extend exact minimax certification of strict $k=3$ Avoider--Enforcer outcomes beyond $N=6$ to $N=7,8,9$ and formalize parity-inversion intervals for $k=4$.
5. **Cross-Registration in Master Archive:** Register the frozen v1.0.0 PDF, SHA-256 manifest, and arXiv tarball in `0thernes-research-archive`.
