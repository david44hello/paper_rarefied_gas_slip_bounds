#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$project_dir"

echo "[1/4] Scanning Lean sources and claim map..."
python3 scripts/audit.py --scan

echo "[2/4] Building RarefiedGasSlip and RegistrySolution..."
lake --no-cache build RarefiedGasSlip RegistrySolution

echo "[3/4] Running kernel dependency audit across CLAIM_MAP.tsv..."
python3 scripts/audit.py

echo "[4/4] Checking PrintAxioms.lean..."
lake env lean PrintAxioms.lean

echo "PASS: RarefiedGasSlip and RegistrySolution build cleanly, source policy passes, and all audited declarations use only Lean's standard foundations."
