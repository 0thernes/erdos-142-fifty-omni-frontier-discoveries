# Contributing

Independent mathematical verification, counterexample hunting, statement-fidelity audits, and stronger formal proofs are warmly welcome.

## Standards for Contributions
1. **Zero-Mathlib Purity (`lean/`):** Maintain `leanprover/lean4:v4.35.0`, `autoImplicit = false`, `relaxedAutoImplicit = false`, zero external Lean dependencies, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`/`bv_decide`, and zero `partial def`.
2. **Axiom Discipline:** Any new theorem or proof must stay strictly within Lean's foundational axioms `{propext, Classical.choice, Quot.sound}` (preferring `{propext, Quot.sound}` where constructive).
3. **Non-Vacuity & Adversarial Coverage:** New formal theorems must be paired with constructive witness tests in `lean/NonVacuity.lean` and hypothesis-sharpness counterexamples in `lean/AdversarialTests.lean`.
4. **Honest Epistemic Boundaries:** Clearly distinguish general theorems (Class B), exact finite certificates (Class C), formal obstructions/refutations (Class D), and zero-Mathlib first formalizations (Class E). Never claim a resolution of Erdős Problem #142 unless a complete asymptotic proof is formally machine-checked.
5. **Dual Licensing:** Code, Lean proofs, and scripts are contributed under Apache-2.0 (`LICENSE`); manuscript prose and documentation under CC-BY-4.0 (`LICENSE-DOCS`).

## Local Verification Before Sharing
Run the full replication checks documented in `REPLICATION.md` (`just verify`).
