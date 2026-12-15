#!/usr/bin/env python3
"""
Live Negative Tamper Test for the Lean 4.35.0 Kernel & Axiom Policy.

Verifies across 4 live isolated probes that our Lean toolchain genuinely REJECTS/DETECTS:
  1. A planted false theorem contradicting D41 (`r_4(7) = 6`),
  2. A planted false theorem contradicting D40 (`aeEnforcerWins 6 = true`),
  3. A proof using `sorry` (surfaces `sorryAx` in `#print axioms`),
  4. A proof sneaking in a custom `axiom` (surfaces `bogus_cheat` in `#print axioms`).

All temporary files live in an isolated temp directory (never mutating `lean/`).
Cross-platform (Windows & Linux via `lake env lean`).
"""

import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
DATA_DIR = ROOT / "data"
DEFAULT_WIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")


def resolve_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    win_lake = DEFAULT_WIN_BIN / "lake.exe"
    if win_lake.exists():
        return str(win_lake)
    raise FileNotFoundError("Could not find `lake` on PATH or in default elan v4.35.0 toolchain.")


def run_lean_snippet(code: str, lake_cmd: str):
    env = os.environ.copy()
    if DEFAULT_WIN_BIN.exists():
        env["PATH"] = str(DEFAULT_WIN_BIN) + os.pathsep + env.get("PATH", "")
    with tempfile.TemporaryDirectory() as tmpd:
        p = Path(tmpd) / "TamperProbe.lean"
        p.write_text(code, encoding="utf-8")
        res = subprocess.run(
            [lake_cmd, "env", "lean", str(p)],
            cwd=str(LEAN_DIR),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=90,
        )
        return (
            res.returncode,
            res.stdout.decode("utf-8", errors="replace"),
            res.stderr.decode("utf-8", errors="replace"),
        )


def main() -> None:
    lake_cmd = resolve_lake()

    # Tamper 1: False claim contradicting D41 (claiming r_4(7) = 6!)
    rc1, out1, err1 = run_lean_snippet(
        "import Solution\n"
        "theorem planted_false_d41 : ∃ A : Nat → Bool,\n"
        "    Omni50.IsKAPFree 4 (fun x => x < 7 ∧ A x = true) ∧ Omni50.cardOn 7 A = 6 := by\n"
        "  decide\n",
        lake_cmd,
    )
    assert rc1 != 0, "Tamper 1 MUST fail type-checking!"
    print(f"[PASS] Tamper 1 rejected (rc={rc1}): planted false D41 claim rejected by Lean kernel.")

    # Tamper 2: False claim contradicting D40 (claiming aeEnforcerWins 6 = true!)
    rc2, out2, err2 = run_lean_snippet(
        "import Solution\n"
        "theorem planted_false_d40 : Omni50.Part4.aeEnforcerWins 6 = true := by decide\n",
        lake_cmd,
    )
    assert rc2 != 0, "Tamper 2 MUST fail type-checking!"
    print(f"[PASS] Tamper 2 rejected (rc={rc2}): planted false D40 Avoider-Enforcer claim rejected by Lean kernel.")

    # Tamper 3: Planted `sorry` surfaces `sorryAx` in `#print axioms`
    rc3, out3, err3 = run_lean_snippet(
        "theorem planted_sorry : 1 = 2 := by sorry\n"
        "#print axioms planted_sorry\n",
        lake_cmd,
    )
    combined3 = (out3 + err3).strip()
    assert "sorryAx" in combined3, f"Tamper 3 MUST expose sorryAx! Got: {combined3}"
    print("[PASS] Tamper 3 caught: `#print axioms` reliably exposes `sorryAx` on incomplete proof.")

    # Tamper 4: Planted custom axiom surfaces custom axiom name in `#print axioms`
    rc4, out4, err4 = run_lean_snippet(
        "axiom bogus_cheat : False\n"
        "theorem planted_cheat : 1 = 2 := bogus_cheat.elim\n"
        "#print axioms planted_cheat\n",
        lake_cmd,
    )
    combined4 = (out4 + err4).strip()
    assert "bogus_cheat" in combined4, f"Tamper 4 MUST expose bogus_cheat! Got: {combined4}"
    print("[PASS] Tamper 4 caught: `#print axioms` reliably exposes custom axiom `bogus_cheat`.")

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    receipt = {
        "all_tamper_tests_passed": True,
        "probes_passed": 4,
        "probes_total": 4,
        "tests": {
            "tamper_1_false_d41_r4_7_eq_6": {
                "rejected_as_expected": True,
                "rc": rc1,
                "diagnostic_excerpt": (out1 + err1).strip()[:300],
            },
            "tamper_2_false_d40_ae_wins_6": {
                "rejected_as_expected": True,
                "rc": rc2,
                "diagnostic_excerpt": (out2 + err2).strip()[:300],
            },
            "tamper_3_planted_sorry_detected": {
                "detected_sorryAx": True,
                "rc": rc3,
                "diagnostic_excerpt": combined3[:300],
            },
            "tamper_4_rogue_axiom_detected": {
                "detected_rogue_axiom": True,
                "rc": rc4,
                "diagnostic_excerpt": combined4[:300],
            },
        },
    }
    out_path = DATA_DIR / "tamper_test_result.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 4/4 NEGATIVE TAMPER TESTS PASSED -> {out_path}")


if __name__ == "__main__":
    main()
