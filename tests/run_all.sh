#!/bin/sh
# Regression gate: run from the repository root.
set -e
cd "$(dirname "$0")/.."
python3 -m unittest -v tests.test_engine
python3 -m unittest -v tests.test_boundary
python3 -m unittest -v tests.test_entry
python3 -m unittest -v tests.test_own_cases
python3 -m unittest -v tests.test_state
python3 -m unittest -v tests.test_improve
python3 -m unittest -v tests.test_tasks
(cd tests/cp84 && PYTHONPATH=../../engine:. python3 -m unittest -v test_cp84)
python3 -m unittest -v tests.test_integrated
python3 -m unittest -v tests.test_hub
python3 -m unittest -v tests.test_invention
python3 -m unittest -v tests.test_masks
python3 -m unittest -v tests.test_partitions
python3 -m unittest -v tests.test_framework
python3 -m unittest -v tests.test_observations
python3 -m unittest -v tests.test_observation_repair
python3 -m unittest -v tests.test_probe_policy
python3 -m unittest -v tests.test_efficiency
python3 -m unittest -v tests.test_feedback
python3 -m unittest -v tests.test_targets
python3 -m unittest -v tests.test_v1
python3 -m unittest -v tests.test_recursive
python3 -m unittest -v tests.test_selective
python3 -m unittest -v tests.test_revisit
python3 -m unittest -v tests.test_controller
python3 -m unittest -v tests.test_value
python3 -m unittest -v tests.test_sustain
python3 -m unittest -v tests.test_v2
python3 -m unittest -v tests.test_full
python3 -m unittest -v tests.test_research
python3 -m unittest -v tests.test_meta
python3 -m unittest -v tests.test_openlab
python3 -m unittest -v tests.test_rc
python3 -m unittest -v tests.test_questions
python3 -m unittest -v tests.test_stability
python3 -m unittest -v tests.test_campaign
python3 -m unittest -v tests.test_repairs
python3 -m unittest -v tests.test_clock
python3 -m unittest -v tests.test_goals
python3 -m unittest -v tests.test_defaults
python3 -m unittest -v tests.test_abstraction
python3 -m unittest -v tests.test_certificate
python3 -m unittest -v tests.test_box
python3 -m unittest -v tests.test_supplied
python3 -m unittest -v tests.test_recover
python3 -m unittest -v tests.test_steps
python3 -m unittest -v tests.test_prover
python3 harness/theory/number_tower.py > /dev/null
python3 -m unittest -v tests.test_genesis
python3 -m unittest -v tests.test_derive
python3 -m unittest -v tests.test_invent
python3 -m unittest -v tests.test_unify
python3 -m unittest -v tests.test_route
python3 -m unittest -v tests.test_bkernel
