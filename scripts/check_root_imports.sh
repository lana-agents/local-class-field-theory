#!/usr/bin/env bash
# Verify that every .lean file is imported by the root file `LocalClassFieldTheory.lean`
# (same check as in `.orchestra/validation.sh`): `scripts/check_root_imports.sh`.
set -euo pipefail
cd "$(dirname "$0")/.."
lake exe mk_all --lib LocalClassFieldTheory --git --check
