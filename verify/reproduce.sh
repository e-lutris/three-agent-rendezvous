#!/bin/sh
# Exact checks of the main theorem. Usage: sh reproduce.sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
${PYTHON:-python3} -B quantum.py
${PYTHON:-python3} -B classical.py
${CC:-cc} -O2 -o "$tmp/classical" classical.c
"$tmp/classical"
echo "Main theorem: all exact checks passed."
