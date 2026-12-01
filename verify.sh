#!/usr/bin/env bash
# Compile every module of the library. Each file is independent
# (no cross-imports), so a plain `lake env lean` per file is enough.
set -u
cd "$(dirname "$0")"
fail=0
for f in HuaCubicSixthMoment/*.lean; do
  printf '%-40s' "$f"
  if out=$(lake env lean "$f" 2>&1); then
    if echo "$out" | grep -q ': error'; then
      echo "FAIL"; echo "$out" | grep ': error' | head -5; fail=1
    else
      echo "ok"
    fi
  else
    echo "FAIL (exit $?)"; echo "$out" | grep -i error | head -5; fail=1
  fi
done
exit $fail
