# Claims Ledger (`CLAIMS.md`)

**Status:** Preprint — not peer reviewed. **Erdős Problem #142 remains OPEN.**

**Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)

---

## Explicit Non-Claims (What This Project Does NOT Claim)

1. **No resolution of Erdős Problem #142:** Nothing in this repository proves an asymptotic formula for $r_k(N)$ as $N \to \infty$, proves $r_k(N) = o(N/\log N)$ for $k \ge 4$, or improves the asymptotic upper-bound exponents of Kelley–Meka (2023) or Leng–Sah–Sawhney (2024).
2. **No claim of 6/6 independent kernels:** Independent verification is **5/5 ABI-compatible Lean 4.35.0 kernels** (`lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin`) across `Solution`, `NonVacuity`, and `AdversarialTests`. The local `lean4lean.exe` binary embeds `4.35.0-nightly-2026-09-06` and fails with an `.olean` ABI header mismatch even on Lean 4.35.0's own `Init/Prelude.olean` (documented under R7 in `LIMITATIONS.md`).
3. **No peer-review endorsement:** This release is an unrefereed independent preprint with reproducible machine-checked proofs and exact-arithmetic computational artifacts.

---

## Epistemic Classification Key

- **Class B (New General Theorems):** Universal mathematical theorems proved for infinite/general parameter families.
- **Class C (Exact Finite/Structural Certificates):** Machine-checked exact finite thresholds, optimal witnesses, or algebraic invariants.
- **Class D (Formal Obstructions & Refutations):** Machine-checked barrier theorems and counterexamples ruling out naive generalizations.
- **Class E (Zero-Mathlib First Formalizations):** Self-contained, dependency-free Lean 4.35.0 formalizations of classical foundational theorems.
- **Axiom Codes (verbatim from `data/verify_axioms_output.txt`):**
  - `P` = `[propext]`
  - `PQ` = `[propext, Quot.sound]` (zero `Classical.choice`)
  - `PCQ` = `[propext, Classical.choice, Quot.sound]`

---

## Complete 50-Discovery Claim-to-Evidence Table (`D01`–`D50`)

| ID | Class | Lean Spec & Theorem (`Challenge.lean` / `Solution.lean`) | Axioms | Exact Oracle Key (`data/omni50_oracle_results.json`) | Primary Verification & Falsification Tests (`tests/test_50_discoveries.py` & `AdversarialTests.lean`) |
|---|---|---|---|---|---|
| D01 | B | `D01_Spec` / `Solution.D01` | PQ | `D01` | `test_d01_d02_d03_part1_beats`, `nv_d01` |
| D02 | B | `D02_Spec` / `Solution.D02` | PQ | `D02` (`1.7143x` matched-$N$ gain) | `test_d01_d02_d03_part1_beats`, `nv_d02`, `adv_01` (zero weight fails) |
| D03 | B | `D03_Spec` / `Solution.D03` | PQ | `D03` (`2.0x` vs carry-free C4) | `test_d01_d02_d03_part1_beats`, `nv_d03`, `adv_02` (non-cyclic residue fails) |
| D04 | B/E | `D04_Spec` / `Solution.D04` | PQ | `D04` | `test_d04_to_d10_part1_theorems` |
| D05 | B/E | `D05_Spec` / `Solution.D05` | PQ | `D05` | `test_d04_to_d10_part1_theorems` |
| D06 | B/C | `D06_Spec` / `Solution.D06` | PQ | `D06` (exact $r_{\{0,y^2\}}(1..40)$) | `test_d04_to_d10_part1_theorems` |
| D07 | C/D | `D07_Spec` / `Solution.D07` | PCQ | `D07` ($r_4(\mathbb{F}_5^2)=11$) | `test_d04_to_d10_part1_theorems`, `nv_d07` |
| D08 | B | `D08_Spec` / `Solution.D08` | PQ | `D08` ($\theta = 1/(q+1)$) | `test_d04_to_d10_part1_theorems` |
| D09 | C/D | `D09_Spec` / `Solution.D09` | PCQ | `D09` ($S(0,4)$ break $a_9=31\ne 30$) | `test_d04_to_d10_part1_theorems` |
| D10 | B | `D10_Spec` / `Solution.D10` | PQ | `D10` | `test_d04_to_d10_part1_theorems` |
| D11 | B | `D11_Spec` / `Solution.D11` | PCQ | `D11` | `test_d11_to_d20_part2_frameworks` |
| D12 | B/C | `D12_Spec` / `Solution.D12` | PQ | `D12` (Pauli Doily $W(3,2)$: $15,5,10$) | `test_d11_to_d20_part2_frameworks`, `nv_d12` |
| D13 | B | `D13_Spec` / `Solution.D13` | PQ | `D13` | `test_d11_to_d20_part2_frameworks` |
| D14 | B | `D14_Spec` / `Solution.D14` | PQ | `D14` ($45.55\times$ at $k=101,M=1001$) | `test_d11_to_d20_part2_frameworks`, `nv_d14`, `adv_03` ($2a < M$ sharp) |
| D15 | B/E | `D15_Spec` / `Solution.D15` | PCQ | `D15` | `test_d11_to_d20_part2_frameworks` |
| D16 | B | `D16_Spec` / `Solution.D16` | PQ | `D16` | `test_d11_to_d20_part2_frameworks` |
| D17 | B | `D17_Spec` / `Solution.D17` | PQ | `D17` | `test_d11_to_d20_part2_frameworks` |
| D18 | B | `D18_Spec` / `Solution.D18` | PQ | `D18` | `test_d11_to_d20_part2_frameworks` |
| D19 | B | `D19_Spec` / `Solution.D19` | PQ | `D19` | `test_d11_to_d20_part2_frameworks` |
| D20 | B/C | `D20_Spec` / `Solution.D20` | PQ | `D20` ($W(3,3)=9$) | `test_d11_to_d20_part2_frameworks`, `nv_d20` |
| D21 | B | `D21_Spec` / `Solution.D21` | PCQ | `D21` | `test_d21_to_d30_part3_algebraic_spectral` |
| D22 | B | `D22_Spec` / `Solution.D22` | PQ | `D22` | `test_d21_to_d30_part3_algebraic_spectral` |
| D23 | B/C | `D23_Spec` / `Solution.D23` | PQ | `D23` ($E(\{0,1,3,4\})=36$) | `test_d21_to_d30_part3_algebraic_spectral`, `adv_04` (3-AP-free $\not\Rightarrow$ Sidon) |
| D24 | B | `D24_Spec` / `Solution.D24` | PQ | `D24` | `test_d21_to_d30_part3_algebraic_spectral` |
| D25 | B | `D25_Spec` / `Solution.D25` | PQ | `D25` | `test_d21_to_d30_part3_algebraic_spectral` |
| D26 | B/C | `D26_Spec` / `Solution.D26` | P | `D26` ($\tilde{\chi}(\Delta_3(5..8))=(-1,0,+1,-2)$) | `test_d21_to_d30_part3_algebraic_spectral`, `nv_d26` |
| D27 | B/E | `D27_Spec` / `Solution.D27` | PQ | `D27` | `test_d21_to_d30_part3_algebraic_spectral` |
| D28 | B | `D28_Spec` / `Solution.D28` | PQ | `D28` | `test_d21_to_d30_part3_algebraic_spectral` |
| D29 | B/E | `D29_Spec` / `Solution.D29` | PQ | `D29` (const-1 Gen. von Neumann) | `test_d21_to_d30_part3_algebraic_spectral`, `nv_d29`, `test_property_d29_generalized_von_neumann` |
| D30 | B/E | `D30_Spec` / `Solution.D30` | PCQ | `D30` ($|A+A|\ge 3|A|-3$) | `test_d21_to_d30_part3_algebraic_spectral`, `nv_d30`, `adv_05` (sharpness at $\{0,1,3,4\}$) |
| D31 | B/E | `D31_Spec` / `Solution.D31` | PQ | `D31` (all-$k$ Varnavides on $\mathbb{Z}/p\mathbb{Z}$) | `test_d31_to_d40_part4_info_games` |
| D32 | B | `D32_Spec` / `Solution.D32` | PQ | `D32` ($D$-flow $\leftrightarrow$ $N$-flow) | `test_d31_to_d40_part4_info_games` |
| D33 | B | `D33_Spec` / `Solution.D33` | PQ | `D33` ($K\cdot\mathrm{Rect}=|E|^2$) | `test_d31_to_d40_part4_info_games` |
| D34 | B/E | `D34_Spec` / `Solution.D34` | PQ | `D34` (CFL 3-party NOF) | `test_d31_to_d40_part4_info_games` |
| D35 | B/E | `D35_Spec` / `Solution.D35` | PQ | `D35` (cyclic-shift cover) | `test_d31_to_d40_part4_info_games` |
| D36 | B | `D36_Spec` / `Solution.D36` | PQ | `D36` ($\tau^*(7)=8/21$, $\tau^*(100)=81/100$) | `test_d31_to_d40_part4_info_games`, `nv_d36`, `adv_06` (gap violation fails) |
| D37 | B | `D37_Spec` / `Solution.D37` | PQ | `D37` | `test_d31_to_d40_part4_info_games` |
| D38 | B | `D38_Spec` / `Solution.D38` | PCQ | `D38` (all $T_m$ Klein-bottle immune) | `test_d31_to_d40_part4_info_games`, `nv_d38`, `adv_07` (non-Szekeres 3-AP-free fails) |
| D39 | B/C | `D39_Spec` / `Solution.D39` | PQ | `D39` ($G_3(1..7)=(1,0,0,1,1,0,0)$) | `test_d31_to_d40_part4_info_games`, `nv_d39` |
| D40 | B/D | `D40_Spec` / `Solution.D40` | PQ | `D40` (AE $+1$-refutation $5\to 6$) | `test_d31_to_d40_part4_info_games`, `nv_d40`, `adv_08` (AE $+1$-monotonicity false) |
| D41 | B | `D41_Spec` / `Solution.D41` | PQ | `D41` ($N=2k-1$ parity fracture) | `test_d41_to_d50_part5_complexity_unification`, `nv_d41`, `adv_09` (even $k=4$ cannot reach 6) |
| D42 | B/E | `D42_Spec` / `Solution.D42` | PCQ | `D42` (Mahaney + container bound) | `test_d41_to_d50_part5_complexity_unification` |
| D43 | B/C | `D43_Spec` / `Solution.D43` | PQ | `D43` ($125^d > 124^d$, deg $\le 5$) | `test_d41_to_d50_part5_complexity_unification` |
| D44 | B | `D44_Spec` / `Solution.D44` | PQ | `D44` | `test_d41_to_d50_part5_complexity_unification`, `adv_10` ($q=0$ guard necessary) |
| D45 | B/D | `D45_Spec` / `Solution.D45` | PQ | `D45` ($z^2+1$ obstruction in $3\mathbb{N}$) | `test_d41_to_d50_part5_complexity_unification` |
| D46 | B | `D46_Spec` / `Solution.D46` | PCQ | `D46` ($L^{2m}$ convexity & $p=2$ optimality) | `test_d41_to_d50_part5_complexity_unification`, `nv_d46`, `adv_11` (odd $L^1$ fails strict convexity) |
| D47 | B | `D47_Spec` / `Solution.D47` | PQ | `D47` ($P_A(2m)=0$, $2P_A(s)\le|A|$) | `test_d41_to_d50_part5_complexity_unification` |
| D48 | B | `D48_Spec` / `Solution.D48` | PQ | `D48` ($10{,}100\times$ at $p=101$) | `test_d41_to_d50_part5_complexity_unification`, `nv_d48`, `adv_12` (cross-ratio $\ne 2$ not 3-AP) |
| D49 | B | `D49_Spec` / `Solution.D49` | PQ | `D49` ($|A|(|A|+1)\le 4N-2$, $B_2\Rightarrow k$-AP-free) | `test_d41_to_d50_part5_complexity_unification` |
| D50 | B | `D50_Spec` / `Solution.D50` | PCQ | `D50` (Six-pillar synthesis) | `test_d41_to_d50_part5_complexity_unification`, `nv_d50` |

---

## Falsifiability Criteria ("What Would Prove Us Wrong")

Any single one of the following observations would immediately falsify a claim in this ledger:
1. Any Lean theorem `Solution.D01`–`Solution.D50` depending on `sorryAx`, a custom `axiom`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
2. Any ABI-compatible Lean 4.35.0 kernel (`lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin`) rejecting `Solution`, `NonVacuity`, or `AdversarialTests`.
3. Any specification in `Challenge.lean` being vacuous (unsatisfiable hypotheses) or allowing a junk-value bypass (e.g., division by zero or `Nat` subtraction truncation) that makes the statement trivially true without capturing the mathematical claim in `paper/main.tex`.
4. Any discrepancy between an exact integer/rational figure reported in `paper/main.tex` and the independent exact-arithmetic computation in `scripts/verify_all_50.py` / `tests/test_50_discoveries.py`.
