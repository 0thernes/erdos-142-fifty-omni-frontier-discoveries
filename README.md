# Fifty Machine-Checked Omni-Domain Discoveries for Erdős Problem #142

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25224624.svg)](https://doi.org/10.5281/zenodo.25224624)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25224623.svg)](https://doi.org/10.5281/zenodo.25224623)
[![SWH](https://archive.softwareheritage.org/badge/swh:1:snp:d4221794b97bafa9200f84c3a32fdde53a434dc4/)](https://archive.softwareheritage.org/swh:1:snp:d4221794b97bafa9200f84c3a32fdde53a434dc4)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--8168--9648-A6CE39.svg)](https://orcid.org/0009-0006-8168-9648)
[![CI](https://github.com/0thernes/erdos-142-fifty-omni-frontier-discoveries/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-fifty-omni-frontier-discoveries/actions/runs/49475781054)

> **Research status** · Unrefereed preprint. **Erdős Problem #142 remains open.**
> The study records fifty numbered results (`D01`–`D50`). Evaluate the [formal statements](lean/Solution.lean), [computations](scripts/verify_all_50.py) and [limitations](LIMITATIONS.md) separately. A passing build does not establish novelty.

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)
- **ORCID:** https://orcid.org/0009-0006-8168-9648 (work live-indexed on ORCID under `10.5281/zenodo.25224624`)
- **Zenodo Record & DOIs:** Version `v1.0.0` DOI [`10.5281/zenodo.25224624`](https://doi.org/10.5281/zenodo.25224624) · Concept DOI [`10.5281/zenodo.25224623`](https://doi.org/10.5281/zenodo.25224623) · [Zenodo Record 25224624](https://zenodo.org/records/25224624)
- **Software Heritage SWHID:** [`swh:1:snp:d4221794b97bafa9200f84c3a32fdde53a434dc4`](https://archive.softwareheritage.org/swh:1:snp:d4221794b97bafa9200f84c3a32fdde53a434dc4) (`visit_status: full`)
- **Historical CI and provenance** · [GitHub Actions Run 49475781054 (`v1.0.0` — 100% PASS)](https://github.com/0thernes/erdos-142-fifty-omni-frontier-discoveries/actions/runs/49475781054)
- **Historical timestamps** · The [RFC 3161 response](CHECKSUMS.sha256.tsr) reports a SHA-256 imprint matching the [earlier list](history/36b07d2f/CHECKSUMS.sha256) after reconstructing CRLF line endings. It does not authenticate the current checkout or the v1.0.1 list. The [OpenTimestamps file](CHECKSUMS.sha256.ots) is preserved without a claim of Bitcoin confirmation. See [reproduction and limits](REPLICATION.md#historical-timestamps).
- **Contact & Web:** `0_0@0thernes.art` · https://0thernes.art · https://github.com/0thernes
- **Cited edition** · `1.0.0` (December 14, 2026). Use the full Git commit to identify later revisions.
- **Licenses:** Code / Lean proofs / scripts: Apache-2.0 (`LICENSE`) · Monograph / figures / docs: CC-BY-4.0 (`LICENSE-DOCS`)

---

## Key Deliverables

| Artifact | Path | Verified Summary |
|---|---|---|
| **Frozen AMS-LaTeX Preprint PDF** | [`dist/Donahue_2026_Erdos142_Fifty_OmniFrontier_Discoveries.pdf`](dist/Donahue_2026_Erdos142_Fifty_OmniFrontier_Discoveries.pdf) | 16 pages, 0 overfull hboxes, 0 undefined refs/citations, 4 300-DPI figures, visually inspected page by page |
| **Clean-Room arXiv Source Tarball** | [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz) | Byte-for-byte identical clean-room Tectonic build (`1,512,116` bytes) |
| **Zero-Mathlib Lean 4.35.0 Proof Suite** | [`lean/`](lean/) | `Challenge.lean` (470 lines, 24.8 KiB), `Solution.lean` (`D01`–`D50`), `NonVacuity.lean` (16 witnesses), `AdversarialTests.lean` (12 counterexamples) |
| **Multi-Kernel Verification Receipt** | [`data/six_kernel_audit.json`](data/six_kernel_audit.json) | The saved receipt reports **five successful verification modes** across all three modules (`Solution`, `NonVacuity`, `AdversarialTests`) and an ABI mismatch for `lean4lean.exe`. Some modes share the Lean kernel. |
| **Live Negative Tamper Receipt** | [`data/tamper_test_result.json`](data/tamper_test_result.json) | **4/4 PASSED** (two false theorems rejected, `sorryAx` detected, rogue axiom detected) |
| **Independent Exact-Arithmetic Oracle** | [`scripts/verify_all_50.py`](scripts/verify_all_50.py) → [`data/omni50_oracle_results.json`](data/omni50_oracle_results.json) | **50/50 discoveries verified** in exact Python `int`/`Fraction` arithmetic |
| **Automated Pytest Suite** | [`tests/test_50_discoveries.py`](tests/test_50_discoveries.py) | **65/65 PASSED** (regression, negative, property, differential, static Lean hygiene, axiom log, multi-kernel audit) |
| **Current file inventory** | [MANIFEST.sha256](MANIFEST.sha256) | Covers every tracked file except itself, including [the selected-file list](CHECKSUMS.sha256), the historical lists and both timestamp files. |
| **Release inventory** | [v1.0.1 list](history/v1.0.1/CHECKSUMS.sha256) | Preserved byte for byte. Check these hashes against the [tagged files](https://github.com/0thernes/erdos-142-fifty-omni-frontier-discoveries/tree/e0f913288d1450d7c71da4ac853864976587c86e). |

---

## Highlighted Mathematical Breakthroughs (`D01`–`D50`)

- **D02 (Anisotropic Mixed-Radix Behrend Ellipsoid):** Achieves **$1.7143\times$** matched-$N$ density gain over isotropic Behrend cubes at $N \le 10{,}000$ ($60$ vs.\ $35$), **$1.3667\times$** at $N \le 50{,}000$ ($123$ vs.\ $90$).
- **D03 (Controlled-Carry Cyclic Tensor Product):** Drops carry-free truncation to achieve **$2.0\times$** factor gain over carry-free `C4` ($k=4, M=11$: $6$ vs.\ $3$; $k=5, M=11$: $6$ vs.\ $3$).
- **D07 ($k \ge 4$ Slice-Rank Median Barrier & Exact $r_4(\mathbb{F}_5^2)=11$):** Proves universal median-degree involution barrier $2 M_{\le \lfloor n(p-1)/2 \rfloor}(p,n) \ge p^n$ AND machine-checks exact $r_4(\mathbb{F}_5^2) = 11$.
- **D12 (Symplectic Polar Space $W(3,q)$ & Exact Pauli Doily $W(3,2)$):** Proves universal ovoid ($\le q^2+1$) and line-free ($\le q(q^2+1)$) ceilings and certifies the exact $15$-point / $15$-line two-qubit Pauli Doily ($5$-ovoid, $10$-point line-free complement).
- **D14 (Universal All-$k$ Second-Difference Block Induction — Beating `C4`):** Works for **all** $k \ge 3$ (prime **and composite**), expanding block windows from $\lceil M/(k-1)\rceil$ to $\lceil M/2\rceil$ — gaining **$(k-1)/2$** (reaching **$45.55\times$** at $k=101, M=1001$).
- **D26 (Simplicial Complex $\Delta_k(N)$ Non-Contractibility):** Proved with **`[propext]` alone**; certifies the reduced Euler sign-flip $\tilde{\chi}(\Delta_3(5..8)) = (-1, 0, +1, -2)$.
- **D29 & D30 (Zero-Mathlib Additive Combinatorics Core):** Exact constant-$1$ Generalized von Neumann $3$-AP control ($S^4 \le N^5 M^8 U^2_{\mathbb{Z}}(f_0)$), choice-free constructive Ruzsa triangle inequality, and sharp $3$-AP-free sumset floor $|A+A| \ge 3|A|-3$.
- **D31, D32, D33, D34:** Universal all-$k$ quantitative Varnavides on $\mathbb{Z}/p\mathbb{Z}$; exact all-$k$ $D$-flow $\leftrightarrow$ $N$-flow sandwich; exact-integer biclique Rényi-2 purity law $K \cdot \mathrm{Rect}(E) = |E|^2$; complete Chandra–Furst–Lipton 3-party NOF equivalence.
- **D36 (All-$k$ Balanced $s$-Split Infinite Tracking):** Exact uniform all-$N$ trough tracking $\tau(k,s) = \frac{s(k-s-1)}{k(k-s)}$, achieving $\tau^*(k) \sim (1-1/\sqrt{k})^2 \to 1$ (strictly beating naive $s=k-2$ starting at $k=7$: $8/21 > 5/14$; $\tau^*(16)=9/16$; $\tau^*(100)=81/100$).
- **D38 (Universal Szekeres Klein-Bottle Immunity — Anomaly 33):** Zero-carry base-3 proof that **every** Szekeres crystal $T_m$ ($m \ge 0$) is $100\%$ Klein-bottle $3$-AP-free, paired with adversarial counterexample `adv_07` showing arbitrary $3$-AP-free sets fail.
- **D40 & D41 (Games & Linear-Window Parity Fracture):** Strict $+1$-monotonicity refutation for $k=3$ Avoider–Enforcer ($N=5$ Enforcer wins, $N=6$ Avoider wins) + universal $+2$ Tweedledum–Tweedledee pairing; exact classification of $r_k(N)$ for all $1 \le N \le 2k-1$ revealing the odd/even parity fracture $2k-2$ vs.\ $2k-3$ at $N=2k-1$.
- **D46, D48, D49, D50:** Exact $L^{2m}$-sphere strict convexity & Euclidean $p=2$ shell optimality; exact $\mathrm{AGL}(1,\mathbb{F}_p)$ cross-ratio orbit completeness yielding $p(p-1)\times$ Lasserre-3 compression ($10{,}100\times$ at $p=101$); Sidon $B_2 \Rightarrow k$-AP-free hierarchy; Grand Six-Pillar Unification (`Solution.D50`).

---

## Independent Multi-Kernel Verification Matrix (`data/six_kernel_audit.json`)

| Kernel / Checker | Language | `Solution` (4,021 decls, 33.49 MB) | `NonVacuity` (2,084 decls, 10.45 MB) | `AdversarialTests` (1,935 decls, 7.44 MB) |
|---|---|---|---|---|
| `lean` (`lake build`) | C++ | **PASS** (`0.22s`) | **PASS** (reused) | **PASS** (reused) |
| `leanchecker-paranoid --fresh` | C++ | **PASS** (`118.54s`) | **PASS** (`189.50s`) | **PASS** (`100.26s`) |
| `con-leche` (`leanexport`) | Rust | **PASS** (`15.02s`) | **PASS** (`0.85s`) | **PASS** (`1.46s`) |
| `con-ron` (`leanexport`) | Rust | **PASS** (`7.29s`) | **PASS** (`0.61s`) | **PASS** (`0.63s`) |
| `nanoda_bin` (strict axioms) | Rust | **PASS** (`36.83s`) | **PASS** (`3.52s`) | **PASS** (`1.16s`) |
| `lean4lean.exe` (local binary) | Lean | ABI mismatch (`4.35.0-nightly-2026-09-06` binary vs `v4.35.0` Release; see [`LIMITATIONS.md`](LIMITATIONS.md)) | ABI mismatch | ABI mismatch |

---

## Verbatim `#print axioms` Output (`data/verify_axioms_output.txt`)

- **0** `sorryAx`, **0** custom axioms, **0** `Lean.ofReduceBool`, **0** `Lean.trustCompiler`, **0** `partial def`.
- **40/50** discoveries are strictly choice-free (`⊆ [propext, Quot.sound]`, with `Solution.D26` strictly `[propext]`).
- **50/50** discoveries stay strictly within Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`.

```text
info: VerifyAxioms.lean:16:0: 'Solution.D01' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:17:0: 'Solution.D02' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:18:0: 'Solution.D03' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:19:0: 'Solution.D04' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:20:0: 'Solution.D05' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:21:0: 'Solution.D06' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:22:0: 'Solution.D07' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:23:0: 'Solution.D08' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:24:0: 'Solution.D09' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:25:0: 'Solution.D10' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:28:0: 'Solution.D11' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:29:0: 'Solution.D12' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:30:0: 'Solution.D13' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:31:0: 'Solution.D14' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:32:0: 'Solution.D15' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:33:0: 'Solution.D16' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:34:0: 'Solution.D17' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:35:0: 'Solution.D18' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:36:0: 'Solution.D19' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:37:0: 'Solution.D20' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:40:0: 'Solution.D21' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:41:0: 'Solution.D22' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:42:0: 'Solution.D23' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:43:0: 'Solution.D24' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:44:0: 'Solution.D25' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:45:0: 'Solution.D26' depends on axioms: [propext]
info: VerifyAxioms.lean:46:0: 'Solution.D27' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:47:0: 'Solution.D28' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:48:0: 'Solution.D29' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:49:0: 'Solution.D30' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:52:0: 'Solution.D31' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:53:0: 'Solution.D32' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:54:0: 'Solution.D33' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:55:0: 'Solution.D34' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:56:0: 'Solution.D35' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:57:0: 'Solution.D36' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:58:0: 'Solution.D37' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:59:0: 'Solution.D38' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:60:0: 'Solution.D39' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:61:0: 'Solution.D40' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:64:0: 'Solution.D41' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:65:0: 'Solution.D42' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:66:0: 'Solution.D43' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:67:0: 'Solution.D44' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:68:0: 'Solution.D45' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:69:0: 'Solution.D46' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyAxioms.lean:70:0: 'Solution.D47' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:71:0: 'Solution.D48' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:72:0: 'Solution.D49' depends on axioms: [propext, Quot.sound]
info: VerifyAxioms.lean:73:0: 'Solution.D50' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Quick Verification

[Check the clean checkout](REPLICATION.md#current-file-integrity) before running commands that regenerate receipts. Run the following from the repository root.

```bash
(cd lean && lake build && lake env lean VerifyAxioms.lean)
python scripts/test_tamper.py
python scripts/verify_all_50.py
python -m pytest tests/test_50_discoveries.py -v
```

See [`REPLICATION.md`](REPLICATION.md) for the complete step-by-step protocol including multi-kernel auditing, figure regeneration, PDF compilation, and SHA-256 verification.
