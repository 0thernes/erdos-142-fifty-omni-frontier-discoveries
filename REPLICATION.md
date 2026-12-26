# Replication Protocol (`REPLICATION.md`)

Start in the root of a clean checkout. [Check the inventory first](#current-file-integrity). Several commands below regenerate tracked files, and binary outputs may depend on the toolchain. Use a separate working copy for reruns. The Lean project uses no external Lake packages.

## Prerequisites
- **Lean 4:** `leanprover/lean4:v4.35.0` (pinned in `lean/lean-toolchain`; zero Mathlib / zero external Lake packages).
- **Optional verification tools for Step 3** `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin` on `PATH` or inside `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/`.
- **Python:** Python 3.12+ with `pytest` (and `matplotlib`, `numpy` only if regenerating figures).
- **LaTeX:** `tectonic` (only if recompiling the monograph PDF).

---

## Step 1: Build Zero-Mathlib Lean 4.35.0 Suite & Audit Axioms

```bash
cd lean
lake build
lake env lean VerifyAxioms.lean
cd ..
```

**Expected result:**
- `Build completed successfully (18 jobs)` with 0 errors and 0 warnings.
- Every `Solution.D01`–`Solution.D50` depends strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`40/50` choice-free, `D26` strictly `[propext]`), with **0** `sorryAx`, **0** custom axioms, and **0** `Lean.ofReduceBool`/`Lean.trustCompiler`.

---

## Step 2: Run Live Negative Tamper Test (4/4)

```bash
python scripts/test_tamper.py
```

**Expected result:** `ALL 4/4 NEGATIVE TAMPER TESTS PASSED` (Lean rejects planted false theorems `r_4(7)=6` and `aeEnforcerWins 6 = true`, detects planted `sorryAx`, and detects planted rogue axiom `bogus_cheat`; writes `data/tamper_test_result.json`).

---

## Step 3: Replay the verification modes (~8 min)

```bash
python scripts/run_6kernels.py
```

The saved [audit](data/six_kernel_audit.json) records successful runs of `lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron` and `nanoda_bin` on `Solution`, `NonVacuity` and `AdversarialTests`. The first two share the Lean kernel. The historical `lean4lean.exe` attempt encountered an ABI mismatch. The replay script expects Windows executable names and writes a new audit file.

---

## Step 4: Run Independent Exact-Arithmetic Oracle & Pytest Suite (< 2 s)

```bash
python scripts/verify_all_50.py
python -m pytest tests/test_50_discoveries.py -v
```

**Expected result:**
- `VERIFIED 50/50 OMNI-FRONTIER DISCOVERIES -> data/omni50_oracle_results.json`
- `65 passed` in `tests/test_50_discoveries.py` (0 failures, 0 skipped).

---

## Step 5: Regenerate Figures & Recompile AMS-LaTeX Monograph

```bash
python scripts/generate_figures.py
cd paper
tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
cd ..
```

**Expected result:**
- Four 300-DPI figures written to `paper/figures/fig1`–`fig4`.
- Clean 16-page PDF written to `paper/build/main.pdf` with **0** `Overfull \hbox` warnings, **0** undefined references/citations, and **0** BibTeX warnings.

---

## Current file integrity

Run these checks before regenerating outputs. Record `git rev-parse HEAD` alongside the results. [MANIFEST.sha256](MANIFEST.sha256) lists all tracked files except itself. [CHECKSUMS.sha256](CHECKSUMS.sha256) covers a smaller selection of the current files. The [inventory workflow](.github/workflows/tree-integrity.yml) also compares the paths in the full list with the Git index.

Use GNU coreutils on an LF checkout.

```bash
sha256sum --strict --check MANIFEST.sha256
sha256sum --strict --check CHECKSUMS.sha256
```

In PowerShell run the following from the repository root.

```powershell
foreach ($list in 'MANIFEST.sha256', 'CHECKSUMS.sha256') {
    foreach ($line in Get-Content -LiteralPath $list) {
        if ($line -cnotmatch '^([a-f0-9]{64})  (.+)$') { throw "Invalid line in $list" }
        $expected = $Matches[1]
        $path = $Matches[2]
        $actual = (Get-FileHash -LiteralPath $path -Algorithm SHA256 -ErrorAction Stop).Hash
        if ($actual -ne $expected) { throw "Digest mismatch for $path" }
    }
}
```

## Historical timestamps

The [v1.0.1 list](history/v1.0.1/CHECKSUMS.sha256) preserves the bytes from [the tagged revision](https://github.com/0thernes/erdos-142-fifty-omni-frontier-discoveries/blob/e0f913288d1450d7c71da4ac853864976587c86e/CHECKSUMS.sha256). Its entries refer to that release, including the documentation as it stood then.

The [RFC 3161 response](CHECKSUMS.sha256.tsr) records a SHA-256 imprint and a time of 15 December 2026 at 05:50:31 GMT. Inspect the response with `openssl ts -reply -in CHECKSUMS.sha256.tsr -text`. Compare the message data with a CRLF reconstruction of the [earlier LF file](history/36b07d2f/CHECKSUMS.sha256) from [commit 36b07d2f](https://github.com/0thernes/erdos-142-fifty-omni-frontier-discoveries/blob/36b07d2f222effcfa201a9b07da97d97895fadd5/CHECKSUMS.sha256). The following Python code performs the comparison in memory.

```python
from hashlib import sha256
from pathlib import Path

imprint = "344976a7650c359463d0344ea3d4034329ea4dccce71601834dc81d91103e0ac"
lf = Path("history/36b07d2f/CHECKSUMS.sha256").read_bytes()
if b"\r" in lf or sha256(lf.replace(b"\n", b"\r\n")).hexdigest() != imprint:
    raise ValueError("The reconstructed bytes differ from the timestamp imprint")
```

The imprint matches that reconstructed byte sequence. It differs from the LF file, the v1.0.1 checksum list and both current lists. This comparison does not validate the issuer's signature, certificate chain or time, establish mathematical priority, or verify a Bitcoin commitment for the [OpenTimestamps file](CHECKSUMS.sha256.ots).
