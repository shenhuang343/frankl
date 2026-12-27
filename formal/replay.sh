#!/usr/bin/env bash
# Run from the formal subdirectory on Linux with Lean, Lake and bubblewrap.
set -euo pipefail
lake build Frankl
lake env lean --trust=0 Audit.lean
lake env leanchecker Frankl
mapfile -t roots < <(awk '/^#print axioms Frankl\./ { print $3 }' Audit.lean)
expected=$(sed -nE 's/^The .*kernel report.* covers ([0-9]+) audited statements.*/\1/p' README.md)
unique=$(printf '%s\n' "${roots[@]}" | LC_ALL=C sort -u | wc -l)
if [[ ! $expected =~ ^[1-9][0-9]*$ ]] || (( ${#roots[@]} != expected || unique != expected )); then
    echo "Expected ${expected:-a documented number of} distinct audited statements. Found ${#roots[@]} entries and $unique distinct names." >&2
    exit 1
fi
echo "Exporting $expected distinct audited statements."
tempdir=$(mktemp -d)
trap 'rm -rf -- "$tempdir"' EXIT
lake env leanexport Frankl -- "${roots[@]}" > "$tempdir/proof.ndjson"
sha256sum "$tempdir/proof.ndjson"
lake check --from-export="$tempdir/proof.ndjson" --paranoid --json
