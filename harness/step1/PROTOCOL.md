# Step 1 run protocol (fixed before any engine run)

Part A (whole problems), each problem run once per engine, in a fresh process, no shared state between problems:
- V114 (`versions/V114`, `python -m psolve.run ENC.py --budget 120`), the last engine with held-out results.
- V188 (`v188_development` after `bootstrap.py`, learned mode exactly as its audit/run.py:
  `python -m psolve.synthesis_engine problem.json --catalogue templates.json --library library.json --seconds 120 --cap 300000`),
  the latest engine that still accepts whole problems. Watchdog kill at 150 s.
- Budget 120 s per problem for both (S1-S4 used 600 s; misses may be rerun at 600 s and reported separately).
- Grading: engine's final answer must equal answers.json exactly. Report solved / wrong / no answer, the engine's own evidence label, and wall time.

Part B (CP103 request kinds), 49 requests from partb_requests.json, submitted in batches of 12 in file order to fresh workspaces:
- native FIFO: Workspace(numeric='fifo', learning='off')
- native both (current default): Workspace(numeric='both', learning='off')
- CP100 predictive: Workspace(learning='predictive', horizon=49)
- full CP103: FullEngine(horizon=49)
- Grading with CP86's independent interpreter: integer programs must match every domain point (or extend a recurrence to 41 terms);
  sequence forecasts must equal the 5 held-back terms. Engines never see partb_hidden.json.

Encodings were checked at small sizes with V114's plain evaluator before freezing (check_enc.py); all matched reference values.
