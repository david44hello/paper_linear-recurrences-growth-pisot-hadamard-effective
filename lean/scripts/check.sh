#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
if rg -n -w 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern' SparseRecurrence SparseRecurrence.lean RegistrySolution.lean; then
  exit 1
fi
lake build
lake build RegistryChallenge
main_output=$(lake env lean PrintAxioms.lean)
support_output=$(lake env lean SupportingAxioms.lean)
output="$main_output
$support_output"
printf '%s\n' "$output"
python3 - "$output" <<'PYTHON'
import pathlib
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", "\n".join(pathlib.Path(name).read_text() for name in ("PrintAxioms.lean", "SupportingAxioms.lean")), re.M)
reported = {}
for name, used, empty in re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))",
    sys.argv[1],
):
    reported[name] = set() if empty else {item.strip() for item in used.split(",")}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if set(expected) != set(reported) or any(used - allowed for used in reported.values()):
    sys.exit("Axiom output was missing an expected declaration or named an unpermitted dependency")
PYTHON
