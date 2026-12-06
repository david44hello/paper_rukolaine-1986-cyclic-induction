#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LEAN_NUM_THREADS=1
export PATH="$HOME/.elan/bin:$PATH"

# Verify zero banned tokens across ALL Lean files (including RegistryChallenge.lean and RegistrySolution.lean)
if grep -rnw -E '\b(admit|native_decide|unsafe|extern|implemented_by|debug\.skipKernelTC|csimp|axiom)\b' Rukolaine.lean Rukolaine/ RegistryChallenge.lean RegistrySolution.lean; then
    echo "ERROR: banned keyword found in Lean sources" >&2
    exit 1
fi
# Verify zero sorry across library sources and RegistrySolution.lean (excluding only !RegistryChallenge.lean)
if find Rukolaine.lean Rukolaine RegistrySolution.lean -name '*.lean' ! -name 'RegistryChallenge.lean' -exec grep -Hn -w 'sorry' {} + | grep -q .; then
    echo "ERROR: sorry found in solution sources" >&2
    exit 1
fi

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake build Rukolaine
python3 scripts/audit.py
