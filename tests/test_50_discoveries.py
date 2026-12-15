"""
Comprehensive Pytest Verification Suite for Omni-50 (Erdos Problem #142).

Covers:
  - Exact oracle regression tests for all 50 discoveries (D01-D50)
  - Falsifiable negative & sharpness boundary tests (matching AdversarialTests.lean)
  - Randomized property-based tests (deterministic seed)
  - Differential cross-checks between independent algorithms
  - Lean 4.35.0 axiom log audit, Palomar Challenge.lean size/line limits, and static hygiene
"""

from __future__ import annotations

import json
import random
import re
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
LEAN_DIR = ROOT / "lean"


@pytest.fixture(scope="module")
def oracle_data():
    path = DATA_DIR / "omni50_oracle_results.json"
    assert path.exists(), f"Missing oracle JSON: {path}"
    return json.loads(path.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. All 50 Discoveries Verified in Exact-Arithmetic Oracle
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("idx", range(1, 51))
def test_all_50_discoveries_present_and_verified(oracle_data, idx):
    key = f"D{idx:02d}"
    assert key in oracle_data, f"Missing discovery {key} in oracle JSON"
    assert oracle_data[key].get("verified") is True, f"Discovery {key} not verified"


def test_key_quantitative_beats(oracle_data):
    # D02: mixed-radix ellipsoid strictly beats isotropic Behrend at matched N
    assert oracle_data["D02"]["max_matched_N_gain"] > 1.7
    # D03: controlled-carry cyclic tensor beats C4 by 2.0x
    assert oracle_data["D03"]["max_D03_vs_C4_gain"] >= 2.0
    # D07: exact r_4(F_5^2) = 11 (correcting false 15/16 claims)
    assert oracle_data["D07"]["exact_r4_F5_2"] == 11
    # D12: Pauli Doily W(3,2) exact 15 pts/lines, max ovoid 5, line-free 10
    assert oracle_data["D12"]["W3_2_points_lines"] == [15, 15]
    assert oracle_data["D12"]["W3_2_exact_max_ovoid"] == 5
    assert oracle_data["D12"]["W3_2_exact_max_line_free"] == 10
    # D14: universal all-k block induction beats old C4 by > 45x at k=101, M=1001
    row101_d14 = next(r for r in oracle_data["D14"]["block_window_gains_at_M1001"] if r["k"] == 101)
    assert row101_d14["block_gain"] > 45.0
    # D20: exact W(3,3) = 9
    assert oracle_data["D20"]["W33_exact"] == 9
    # D36: balanced s-split infinite tracking strictly beats s=k-2 at k=7 (8/21 > 5/14)
    row7 = next(r for r in oracle_data["D36"]["tau_star_table"] if r["k"] == 7)
    assert Fraction(row7["tau_star"]) == Fraction(8, 21)
    assert Fraction(row7["tau_star"]) > Fraction(row7["s_k_minus_2_tau"])
    # D38: universal Szekeres Klein-bottle immunity verified through T_6
    assert len(oracle_data["D38"]["verified_crystals"]) == 6
    assert all(c["klein_bottle_free"] for c in oracle_data["D38"]["verified_crystals"])
    # D40: strict +1-monotonicity refutation on Avoider-Enforcer k=3
    ae = oracle_data["D40"]["AE_k3_outcomes_N3_to_8"]
    assert ae["4"] == "AV" and ae["5"] == "ENF" and ae["6"] == "AV"
    # D41: exact N=2k-1 parity fracture
    for row in oracle_data["D41"]["parity_fracture_k3_to_10"]:
        k = row["k"]
        expected = (2 * k - 2) if (k % 2 == 1) else (2 * k - 3)
        assert row["r_k_2k_minus_1"] == expected
    # D43: L8 (9 triples, 125 indep sets) vs R8 (8 triples, 124 indep sets)
    assert oracle_data["D43"]["L8_triples_and_I3"] == [9, 125]
    assert oracle_data["D43"]["R8_triples_and_I3"] == [8, 124]
    # D48: AGL(1, F_101) compression factor = 10,100x
    row101 = next(r for r in oracle_data["D48"]["compression_table"] if r["p"] == 101)
    assert row101["compression_factor"] == 10100


# ---------------------------------------------------------------------------
# 2. Falsifiable Negative & Sharpness Boundary Tests
# ---------------------------------------------------------------------------

def is_kap_free(seq, k):
    s = set(seq)
    arr = sorted(s)
    for i, a in enumerate(arr):
        for j in range(i + 1, len(arr)):
            d = arr[j] - a
            if all((a + t * d) in s for t in range(2, k)):
                return False
    return True


def test_negative_d14_half_window_sharpness():
    """Dropping 2*a < M (e.g., M=4, A={0,2}) immediately breaks k-AP-freeness of tensor lift."""
    M = 4
    A = [0, 2]
    B = [0, 1]
    lifted = [a + M * b for a in A for b in B]
    assert is_kap_free(A, 3) and is_kap_free(B, 3)
    assert not is_kap_free(lifted, 3)  # (0, 2, 4) is a 3-AP!


def test_negative_d38_non_szekeres_violates_klein_bottle():
    """{1, 3, 4} in [1, 5] is 3-AP-free yet violates Klein-bottle 1 + 2*4 + 3 = 12 = 2*5 + 2."""
    B = [1, 3, 4]
    assert is_kap_free(B, 3)
    N2 = 5
    assert 1 + 2 * 4 + 3 == 2 * N2 + 2 and 1 != 3


def test_negative_d30_sumset_sharp_floor():
    """A = {0, 1, 3, 4} is 3-AP-free with |A|=4 and |A+A| = 9 = 3|A|-3 (cannot improve to 3|A|-2)."""
    A = [0, 1, 3, 4]
    assert is_kap_free(A, 3)
    sumset = {x + y for x in A for y in A}
    assert len(sumset) == 9 == 3 * len(A) - 3


def test_negative_d45_non_intersective_z2_plus_1():
    """3*N has density 1/3 and avoids ALL differences z^2 + 1."""
    mult3 = [3 * i for i in range(150)]
    diffs = {x - y for x in mult3 for y in mult3 if x > y}
    for z in range(30):
        assert (z * z + 1) not in diffs


# ---------------------------------------------------------------------------
# 3. Randomized Property-Based & Differential Cross-Checks
# ---------------------------------------------------------------------------

def test_property_d30_constructive_ruzsa_triangle_random():
    rng = random.Random(142_2026)
    for _ in range(80):
        N = rng.randint(5, 18)
        A = {x for x in range(N) if rng.random() < 0.4}
        B = {x for x in range(N) if rng.random() < 0.4}
        C = {x for x in range(N) if rng.random() < 0.4}
        diff_AC = {a - c for a in A for c in C}
        diff_AB = {a - b for a in A for b in B}
        diff_BC = {b - c for b in B for c in C}
        assert len(B) * len(diff_AC) <= len(diff_AB) * len(diff_BC)


def test_property_d29_generalized_von_neumann_random():
    rng = random.Random(142_29)
    for N in [5, 7, 9, 11]:
        f0 = [rng.randint(-3, 3) for _ in range(N)]
        f1 = [rng.randint(-2, 2) for _ in range(N)]
        f2 = [rng.randint(-2, 2) for _ in range(N)]
        M = 2
        S = sum(f0[x] * f1[(x + d) % N] * f2[(x + 2 * d) % N] for x in range(N) for d in range(N))
        U2 = sum(
            f0[x] * f0[(x + h1) % N] * f0[(x + h2) % N] * f0[(x + h1 + h2) % N]
            for x in range(N) for h1 in range(N) for h2 in range(N)
        )
        assert U2 >= 0
        assert S ** 4 <= (N ** 5) * (M ** 8) * U2


def test_property_d46_even_power_midpoint_convexity():
    rng = random.Random(142_46)
    for m in range(1, 6):
        for _ in range(100):
            y = rng.randint(-12, 12)
            h = rng.randint(-10, 10)
            x, z = y - h, y + h
            lhs = x ** (2 * m) + z ** (2 * m)
            rhs = 2 * (y ** (2 * m)) + 2 * (h ** (2 * m))
            assert lhs >= rhs
            if lhs == 2 * (y ** (2 * m)):
                assert x == z


def test_differential_d32_dflow_periodic_tiling():
    """Independently verify D32 periodic tile (k, D)-AP-freeness across multiple (k, D)."""
    for k, D in [(3, 2), (3, 3), (4, 2), (4, 3), (5, 2)]:
        L = (k - 1) * D + 1
        P = k * D
        # Pick maximal k-AP-free B in [0, L) via simple greedy
        B = []
        for x in range(L):
            if is_kap_free(B + [x], k):
                B.append(x)
        Bset = set(B)
        tiled = [x for x in range(4 * P) if (x % P) in Bset]
        tset = set(tiled)
        for a in tiled:
            for d in range(1, D + 1):
                assert not all((a + j * d) in tset for j in range(k))


def test_differential_d48_cross_ratio_orbits():
    """Verify exact AGL(1, F_p) orbit count = p - 2 and orbit size = p(p-1) for p = 5, 7, 11."""
    for p in [5, 7, 11]:
        buckets = {}
        for x in range(p):
            for y in range(p):
                if y == x:
                    continue
                inv_dy = pow((y - x) % p, p - 2, p)
                for z in range(p):
                    if z == x or z == y:
                        continue
                    cr = ((z - x) * inv_dy) % p
                    assert cr not in (0, 1)
                    buckets[cr] = buckets.get(cr, 0) + 1
                    is_ap = ((x + z) % p == (2 * y) % p)
                    assert is_ap == (cr == 2)
        assert len(buckets) == p - 2
        assert all(cnt == p * (p - 1) for cnt in buckets.values())


# ---------------------------------------------------------------------------
# 4. Lean 4.35.0 Integrity, Axiom Audit & Palomar Constraints
# ---------------------------------------------------------------------------

def test_lean_static_hygiene_zero_sorry_zero_axiom_zero_native_decide():
    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    lean_files = [p for p in lean_files if ".lake" not in p.parts]
    assert len(lean_files) >= 11
    forbidden = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\s+", "custom axiom"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bbv_decide\b", "bv_decide"),
        (r"^\s*partial\s+def\b", "partial def"),
    ]
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        clean = re.sub(r"/-.*?-/", "", text, flags=re.S)
        clean = re.sub(r"--[^\n]*", "", clean)
        for pat, label in forbidden:
            matches = re.findall(pat, clean, flags=re.M)
            assert not matches, f"Forbidden `{label}` found in {lf.relative_to(ROOT)}: {matches}"


def test_palomar_challenge_size_limits():
    ch = LEAN_DIR / "Challenge.lean"
    assert ch.exists()
    text = ch.read_text(encoding="utf-8")
    lines = text.splitlines()
    nbytes = ch.stat().st_size
    assert len(lines) <= 1000, f"Challenge.lean exceeds 1000 lines: {len(lines)}"
    assert nbytes <= 100 * 1024, f"Challenge.lean exceeds 100 KiB: {nbytes}"


def test_axiom_audit_output_clean():
    ax_file = DATA_DIR / "verify_axioms_output.txt"
    assert ax_file.exists(), "Missing data/verify_axioms_output.txt"
    text = ax_file.read_text(encoding="utf-8")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    found_solutions = set()
    for line in text.splitlines():
        m = re.search(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            name, ax_str = m.group(1), m.group(2)
            axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
            assert axioms.issubset(allowed), f"Disallowed axiom in {name}: {axioms - allowed}"
            if name.startswith("Solution.D"):
                found_solutions.add(name)
        assert "sorryAx" not in line
        assert "Lean.ofReduceBool" not in line
        assert "Lean.trustCompiler" not in line
    assert len(found_solutions) == 50, f"Expected 50 Solution.D* audits, got {len(found_solutions)}"


def test_version_file_consistency():
    ver = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    assert ver == "1.0.0"
    lake = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    assert f'version = "{ver}"' in lake
    assert "autoImplicit = false" in lake
    assert "relaxedAutoImplicit = false" in lake


def test_multi_kernel_audit_receipt():
    audit_path = DATA_DIR / "six_kernel_audit.json"
    assert audit_path.exists(), "Missing data/six_kernel_audit.json"
    audit = json.loads(audit_path.read_text(encoding="utf-8"))
    assert audit["all_5_abi_compatible_kernels_passed_all_modules"] is True
    for mod in ("Solution", "NonVacuity", "AdversarialTests"):
        m = audit["modules"][mod]
        assert m["all_5_abi_compatible_passed"] is True
        assert m["1_lean_lake_build"]["ok"] is True
        assert m["2_leanchecker_paranoid"]["ok"] is True
        assert m["4_con_leche"]["ok"] is True
        assert m["5_con_ron"]["ok"] is True
        assert m["6_nanoda_bin"]["ok"] is True
        assert "with no typechecker errors" in m["6_nanoda_bin"]["stdout"]
        assert m["3_lean4lean"]["abi_mismatch_nightly_vs_release"] is True
