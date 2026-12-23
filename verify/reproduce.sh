#!/bin/sh
# Exact checks of Theorems 1, 2 and 3. Usage: sh reproduce.sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
${PYTHON:-python3} -B quantum.py
${PYTHON:-python3} -B classical.py
${PYTHON:-python3} -B limit.py
${CC:-cc} -O2 -o "$tmp/classical" classical.c
"$tmp/classical"
echo "Theorems 1, 2 and 3: all exact checks passed."
