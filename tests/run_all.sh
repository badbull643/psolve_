#!/bin/sh
# Regression gate: run from the repository root.
set -e
cd "$(dirname "$0")/.."
python3 -m unittest -v tests.test_engine
python3 -m unittest -v tests.test_boundary
(cd tests/cp84 && PYTHONPATH=../../engine:. python3 -m unittest -v test_cp84)
