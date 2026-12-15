# Replication Protocol (`REPLICATION.md`)

Every mathematical theorem, axiom audit, multi-kernel verification, exact-arithmetic computation, figure, and compiled PDF in this release is 100% reproducible from source with zero external Lean dependencies.

## Prerequisites
- **Lean 4:** `leanprover/lean4:v4.35.0` (pinned in `lean/lean-toolchain`; zero Mathlib / zero external Lake packages).
- **Optional Independent Kernels (for Step 3):** `leanchecker-paranoid`, `lean4export`, `con-leche`, `con-ron`, `nanoda_bin` on `PATH` or inside `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/`.
- **Python:** Python 3.12+ with `pytest` (and `matplotlib`, `numpy` only if regenerating figures).
- **LaTeX:** `tectonic` (only if recompiling the monograph PDF).

---

## Step 1: Build Zero-Mathlib Lean 4.35.0 Suite & Audit Axioms

```bash
cd lean
lake build
lake env lean VerifyAxioms.lean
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

## Step 3: Run Independent Multi-Kernel Audit (~8 min)

```bash
python scripts/run_6kernels.py
```

**Expected result:** `Solution`, `NonVacuity`, and `AdversarialTests` all pass **5/5 ABI-compatible kernels** (`lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin`), with `lean4lean.exe` honestly logged as `ABI_MISMATCH` (`4.35.0-nightly-2026-09-06` vs `v4.35.0` Release); writes `data/six_kernel_audit.json`.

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
```

**Expected result:**
- Four 300-DPI figures written to `paper/figures/fig1`–`fig4`.
- Clean 16-page PDF written to `paper/build/main.pdf` with **0** `Overfull \hbox` warnings, **0** undefined references/citations, and **0** BibTeX warnings.

---

## Step 6: Verify Cryptographic Checksums (`CHECKSUMS.sha256`)

**PowerShell (Windows):**
```powershell
Get-Content CHECKSUMS.sha256 | ForEach-Object {
  $hash, $rel = $_ -split '\s+', 2
  $actual = (Get-FileHash -Algorithm SHA256 -LiteralPath $rel).Hash.ToLower()
  if ($actual -ne $hash.ToLower()) { throw "MISMATCH: $rel" }
}
"ALL CHECKSUMS VERIFIED OK"
```

**POSIX (`sha256sum`):**
```bash
sha256sum -c CHECKSUMS.sha256
```
