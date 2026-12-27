#!/usr/bin/env bash
# Usage: bash verify.sh
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for name in check support; do
    g++ -std=c++20 -O3 -Wall -Wextra "$name.cpp" -lgmpxx -lgmp -o "$work/$name"
done
g++ -std=c++20 -O3 -Wall -Wextra read.cpp -o "$work/read"
python3 -IBS challenge.py >"$work/challenged.txt"
diff -u challenged.txt "$work/challenged.txt"
"$work/check" --stream 2>"$work/checked.txt" | python3 -IBS replay.py >"$work/replayed.txt"
diff -u checked.txt "$work/checked.txt"
diff -u replayed.txt "$work/replayed.txt"
echo 'Closed supports verified.'
python3 -IBS catalog.py >"$work/catalog"
"$work/support" --stream 2>"$work/supports.txt" | "$work/read" "$work/catalog" >"$work/read.txt"
diff -u supports.txt "$work/supports.txt"
diff -u read.txt "$work/read.txt"
echo 'Remaining supports verified.'
# Use an empty stream and a fake header. The first required replacement
# must be found and checked. Disable core dumps on the failure paths.
ulimit -c 0
python3 -IBS - "$work/read" "$work/catalog" <<'PY'
import subprocess, sys
for data in (b'', b'\x00\x00\x00\x00'):
    result = subprocess.run(sys.argv[1:], input=data, capture_output=True)
    if not result.returncode or b'replay failure' not in result.stderr:
        raise ValueError('negative test')
print('Truncated stream and malformed header rejected.')
PY
