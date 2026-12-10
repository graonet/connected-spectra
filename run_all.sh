#!/usr/bin/env bash
# Reproduce every computational claim in the manuscript. Logs to logs/.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
echo "connected spectra — reproduction run $(date -u +%Y-%m-%dT%H:%M:%SZ)"
python3 --version; echo

run () { local n="$1"; shift; echo "==> $n"; "$@" 2>&1 | tee "logs/${n}.log"; echo; }

run examples          python3 test_examples.py 6
run switching         python3 switching.py 600
run switching_edge    python3 test_switching_edge_cases.py
run certificate       python3 test_certificate.py 5
run chemistry         python3 test_chemistry.py
run density           python3 test_density.py

echo "All logs in logs/"
