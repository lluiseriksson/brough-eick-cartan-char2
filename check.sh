#!/usr/bin/env bash
set -euo pipefail
python3 verify/verify_zero_float.py --check
python3 verify/hp_check.py
python3 scripts/check_tex_parity.py
pytest -v -W error tests/test_all.py
(cd lean && lake build && lake env lean AuditAxioms.lean)
sha256sum -c SHA256SUMS
echo "ALL_CHECKS_GREEN"
