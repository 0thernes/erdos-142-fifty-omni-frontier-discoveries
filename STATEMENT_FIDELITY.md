# Statement Fidelity & Anti-Loophole Audit (`STATEMENT_FIDELITY.md`)

**Purpose:** Formal proofs can be syntactically sound while mathematically vacuous if definitions hide junk values (e.g., `x / 0 = 0`, truncated `Nat` subtraction `a - b = 0`, empty domains, or mismatched quantifiers). This document audits the literal fidelity between the mathematical theorems in `paper/main.tex` and their zero-Mathlib Lean 4.35.0 specifications in `lean/Challenge.lean` and `lean/Omni50/Core.lean`.

---

## 1. Core Definitions Audit (`lean/Omni50/Core.lean`)

| Mathematical Concept | Lean Definition (`Omni50/Core.lean`) | Loophole Check |
|---|---|---|
| $k$-AP-free on $\mathbb{N}$ | `IsKAPFree k A := ∀ a d, 0 < d → ¬(∀ j, j < k → A (a + j * d))` | Strictly enforces `0 < d` (nontrivial step); no `Nat` subtraction; works for all $k \ge 3$ and all predicates `A : Nat → Prop`. |
| $3$-AP-free on $\mathbb{N}$ | `Is3APFree A := ∀ x y z, A x → A y → A z → x + z = 2 * y → x = z` | Equivalently rules out nontrivial $(x,y,z)$ with $x+z=2y$ and $x \ne z$ without requiring ordering or subtraction. |
| Cyclic $k$-AP-free in $\mathbb{Z}/M\mathbb{Z}$ | `IsCyclicKAPFree M k A := ∀ a d, 0 < d → d < M → ¬(∀ j, j < k → A ((a + j * d) % M))` | Strictly requires `0 < d < M` (nontrivial residue step modulo $M$); `M > 0` explicitly hypothesized in every theorem using it. |
| Cardinality on $[0, N)$ | `cardOn N A` via exact `List.range N` counting | Exact finite sum over `[0, N)`; never conflates infinite support outside `[0, N)` with cardinality on `[0, N)`. |
| Sidon ($B_2$) set | `IsSidon A := ∀ a b c d, A a → A b → A c → A d → a ≤ b → c ≤ d → a + b = c + d → (a = c ∧ b = d)` | Exact canonical unordered-pair uniqueness definition; zero subtraction. |

---

## 2. Explicit Hypothesis-Sharpness & Non-Vacuity Witnesses

### Non-Vacuity (`lean/NonVacuity.lean` — 16 Machine-Checked Constructive Witnesses)
Every major universal theorem has an explicit concrete instance instantiated in `NonVacuity.lean` proving its hypothesis bundle is simultaneously satisfiable (non-vacuous), including:
- `nv_d01` (LP-dual ceiling on explicit $k=3$ hypergraph),
- `nv_d02` (anisotropic ellipsoid with $w=(1,2)$, $B=(5,5)$),
- `nv_d03` (controlled-carry cyclic lift $M=5, k=3$),
- `nv_d07` ($r_4(\mathbb{F}_5^2)=11$ witness),
- `nv_d12` (Pauli Doily $W(3,2)$ $5$-ovoid & $10$-point line-free complement),
- `nv_d14` (all-$k$ composite $k=4, M=7$ second-diff lift),
- `nv_d20` ($W(3,3)=9$),
- `nv_d26` ($\tilde{\chi}(\Delta_3(5..8))=(-1,0,+1,-2)$),
- `nv_d29` (Generalized von Neumann on odd $N=5$),
- `nv_d30` (Ruzsa triangle + $|A+A|\ge 3|A|-3$ on $\{0,1,3,4\}$),
- `nv_d36` (balanced $s$-split infinite block tracking at $k=7, s=4$),
- `nv_d38` (Szekeres crystal $T_2 = \{1,2,4,5\}$ Klein-bottle immunity),
- `nv_d39` (impartial $3$-AP nimbers $G_3(1..7)$),
- `nv_d40` (Avoider–Enforcer $+1$-monotonicity refutation $5\to 6$),
- `nv_d41` (linear-window $N=2k-1$ parity fracture at $k=3,4$),
- `nv_d46`, `nv_d48`, `nv_d50` ($L^{2m}$ convexity, $\mathrm{AGL}(1,\mathbb{F}_5)$ cross-ratio completeness, six-pillar synthesis).

### Adversarial Counterexamples (`lean/AdversarialTests.lean` — 12 Machine-Checked Counterexamples)
To verify that hypotheses are mathematically necessary (not redundant artifacts), `AdversarialTests.lean` formally proves 12 boundary counterexamples:
1. `adv_01` (D02): Zero weight $w_i=0$ breaks ellipsoid $3$-AP-freeness.
2. `adv_02` (D03): Non-cyclic $3$-AP-free residue set fails controlled-carry lift.
3. `adv_03` (D14): Violating $2a < M$ ($a = M/2$) breaks second-difference block induction.
4. `adv_04` (D23): $\{0,1,3,4\}$ is $3$-AP-free yet NOT Sidon ($0+4=1+3$).
5. `adv_05` (D30): $|A+A| \ge 3|A|-3$ is tight at $\{0,1,3,4\}$ ($|A|=4, |A+A|=9$).
6. `adv_06` (D36): Violating block-gap inequality permits cross-block $k$-APs.
7. `adv_07` (D38): Arbitrary $3$-AP-free sets fail Klein-bottle immunity ($\{1,3,4\} \subseteq [1,5]$ satisfies $1 + 2\cdot 4 + 3 = 12 = 2\cdot 5 + 2$).
8. `adv_08` (D40): Strict $+1$-monotonicity fails for $k=3$ Avoider–Enforcer (`aeEnforcerWins 5 = true` yet `aeEnforcerWins 6 = false`).
9. `adv_09` (D41): At even $k=4, N=7$, no $4$-AP-free subset achieves cardinality $6$ (confirming $r_4(7)=5$, not $6$).
10. `adv_10` (D44): Stride $q=0$ breaks stride-fiber decomposition (proving `(hq : 0 < q)` is strictly required).
11. `adv_11` (D46): Odd exponent ($L^1$) fails strict midpoint convexity ($0^1 + 2^1 = 2\cdot 1^1$ with $0 \ne 2$).
12. `adv_12` (D48): Distinct $\mathbb{F}_5$ triple $(0,1,3)$ with cross-ratio $\rho=3 \ne 2$ is NOT a cyclic $3$-AP.

---

## 3. Specification Budget & Palomar Hygiene
- `lean/Challenge.lean`: **470 lines, 25,419 bytes (24.82 KiB)** — strictly below the Palomar `1,000`-line / `100`-KiB ceiling.
- `lean/lakefile.toml`: `autoImplicit = false`, `relaxedAutoImplicit = false`.
- `lean/comparator.json`: `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error = true`.
- Static hygiene checks (`tests/test_50_discoveries.py`) automatically scan all `.lean` files for `sorry`, `admit`, custom `axiom`, `native_decide`, `bv_decide`, and `partial def`, asserting **0 occurrences**.
