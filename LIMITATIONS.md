# Limitations & Honest Epistemic Boundaries (`LIMITATIONS.md`)

**Status:** Preprint — not peer reviewed. **Erdős Problem #142 remains OPEN.**

This document records every known mathematical boundary, environment limitation, and verification caveat under the Build Standard v1.2.0 R7 finding taxonomy (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).

---

## 1. Open Asymptotic Frontier (Scope Boundary — Not Claimed)
- **Erdős Problem #142 remains OPEN.** The fifty machine-checked theorems (`D01`–`D50`) establish exact algebraic/combinatorial laws, constructive finite and multi-scale improvements (`D02`, `D03`, `D14`, `D36`), exact finite thresholds (`D07`, `D12`, `D20`, `D26`, `D39`, `D40`), sharp formal obstructions (`D07`, `D09`, `D40`, `D45`), and zero-Mathlib first formalizations (`D27`, `D29`, `D30`, `D31`, `D34`, `D42`).
- They do **not** establish an asymptotic formula for $r_k(N)$ as $N \to \infty$, prove $r_k(N) = o(N/\log N)$ for $k \ge 4$, or close the asymptotic exponent gap between Behrend's lower bound $\exp(-c\sqrt{\log N})$ and Kelley–Meka's upper bound $\exp(-c(\log N)^{1/12})$.

## 2. R7 Finding (`issue`): Local `lean4lean.exe` Nightly-vs-Release `.olean` ABI Mismatch
- **Classification:** `issue` (external environment/toolchain binary mismatch, NOT a mathematical or Lean proof failure).
- **Observation:** The locally installed binary `C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean4lean.exe` (`33,063,936` bytes) embeds internal commit/version string `4.35.0-nightly-2026-09-06`. When invoked on `Solution`, `NonVacuity`, `AdversarialTests`, or even Lean 4.35.0 Release's own `Init/Prelude.olean`, it exits immediately with `incompatible header`.
- **Mitigation & Honest Reporting:** All three audited modules (`Solution`, `NonVacuity`, `AdversarialTests`) were independently verified by **five ABI-compatible independent kernels** (`lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin`) with **100% PASS** (0 typechecker errors, strict axiom checking). All files, JSON receipts, and the paper explicitly report **5/5 ABI-compatible kernels PASSED** and never claim 6/6.

## 3. Finite-Window Scope of Exhaustive Certificates
- Exact finite certificates (`D06` $N \le 40$, `D07` $r_4(\mathbb{F}_5^2)=11$, `D12` $W(3,2)$, `D20` $W(3,3)=9$, `D26` $\tilde{\chi}(\Delta_3(5..8))$, `D39` $G_3(1..7)$, `D40` AE $N=3..6$) are certified strictly on the stated finite domains. Where general infinite/universal laws accompany them (e.g., `D07` slice-rank median barrier for all $p,n$; `D12` $W(3,q)$ ceilings for all $q$; `D38` Szekeres Klein-bottle immunity for all $m \ge 0$; `D41` linear-window classification for all $k \ge 3$), the universal claims are proved deductively for all parameters without finite truncation.

## 4. `Classical.choice` Footprint
- **40/50** discoveries are strictly constructive / choice-free (`⊆ {propext, Quot.sound}`, with `Solution.D26` strictly `{propext}`).
- **10/50** discoveries (`D07`, `D09`, `D11`, `D15`, `D21`, `D30`, `D38`, `D42`, `D46`, and the bundled master theorem `D50`) use `Classical.choice` (e.g., via `Classical.em` or finite decidability helpers in Lean core). None use `sorryAx`, custom axioms, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

## 5. AI-Assistance & CRediT Disclosure
- **Conceptualization, research direction, epistemic standards, review, and overall responsibility:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA).
- **AI-Assisted Engineering:** Google Antigravity / Gemini assisted in drafting Lean 4 proof scripts, Python exact-arithmetic verification oracles, publication figures, and AMS-LaTeX exposition.
- **Verification Independence:** No mathematical claim relies on AI assertion; every theorem is independently machine-checked by five Lean 4.35.0 kernels (C++ and Rust) and cross-verified by an independent exact-arithmetic Python test suite (`65/65` passing) plus live negative tamper testing (`4/4`).
