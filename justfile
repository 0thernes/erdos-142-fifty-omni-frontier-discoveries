# Task runner for Fifty Machine-Checked Omni-Domain Discoveries (Erdős Problem #142)

default:
    @just --list

build:
    cd lean && lake build

axioms:
    cd lean && lake env lean VerifyAxioms.lean

kernels:
    python scripts/run_6kernels.py

tamper:
    python scripts/test_tamper.py

oracle:
    python scripts/verify_all_50.py

test:
    python -m pytest tests/test_50_discoveries.py -v

figures:
    python scripts/generate_figures.py

paper:
    cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates

verify: build axioms tamper oracle test
    @echo "All core verification gates passed."
