#!/bin/sh
# Run from any directory. Supply ISABELLE if the executable is outside PATH.
set -eu
cd "$(dirname "$0")/.."
python3 scripts/verify_release.py
python3 scripts/check_suarez_coverage.py
python3 scripts/foundations/check.py
case "${1:-}" in
  --offline) exit 0 ;;
  "") ;;
  *) echo "Usage: sh scripts/verify.sh [--offline]" >&2; exit 2 ;;
esac
isa="${ISABELLE:-isabelle}"
lake build
lake build Scholasticism.Aquinas.TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns
lake env lean scripts/check_theology_logical_axioms.lean
lake env lean scripts/check_suarez_logical_axioms.lean
lake env lean scripts/check_suarez_connections.lean
lake env lean scripts/foundations/Consequences.lean
"$isa" build -b -D isabelle
"$isa" process -d isabelle -l Scholastic_Theology -f scripts/check_theology_proofs.ML
"$isa" process -d isabelle -l Suarez -f scripts/check_suarez_connections.ML
"$isa" process -d isabelle -l Suarez -f scripts/check_suarez_oracles.ML
mkdir -p output/audit-work
python3 scripts/foundations/extra.py
"$isa" process -d isabelle -l Scholastic_Theology -T output/audit-work/Aquinas_TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns
"$isa" process -d isabelle -l Suarez -T scripts/foundations/Consequences
echo "Release checks passed."
