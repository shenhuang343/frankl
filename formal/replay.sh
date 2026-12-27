#!/usr/bin/env bash
# Run from the formal subdirectory on Linux with Lean, Lake and bubblewrap.
set -euo pipefail
lake build Frankl
lake env lean --trust=0 Audit.lean
lake env leanchecker Frankl
mapfile -t roots < <(awk '/^#print axioms Frankl\./ { print $3 }' Audit.lean)
if (( ${#roots[@]} != 351 )); then
    echo "Expected 351 audited statements." >&2
    exit 1
fi
tempdir=$(mktemp -d)
trap 'rm -rf -- "$tempdir"' EXIT
lake env leanexport Frankl -- "${roots[@]}" > "$tempdir/proof.ndjson"
sha256sum "$tempdir/proof.ndjson"
lake check --from-export="$tempdir/proof.ndjson" --paranoid --json
