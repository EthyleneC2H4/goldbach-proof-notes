#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
: "${LEAN_PATH:?Supply the locked Mathlib environment}"
lean --version |grep -F '4.36.0'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp lean/*.lean probe_grid.py "$tmp/"
(cd "$tmp" && python3 -B probe_grid.py)
cmp "$tmp/examples.json" examples.json
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
echo '#print axioms Conjectures.Goldbach.IntegerCostEventualPeriod' >>IntegerCostEventualPeriod.lean
for f in IntegerCostEventualPeriod IntegerCostOnset IntegerCostSharp;do
  lean -j1 -s160000 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -o "$f.olean" "$f.lean" >"$f.log" 2>&1|| { head -22 "$f.log";exit 1; }
  python3 -B - "$f" <<'PY'
from pathlib import Path as P
import sys,re
f=sys.argv[1]
t=' '.join(P(f+'.log').read_text().split())
ns=re.findall(r'^#print axioms (\S+)',P(f+'.lean').read_text(),re.M)
assert ns and all(q not in t for q in ('warning:', 'error:', 'sorryAx'))
for n in ns:
    allowed='[propext, Quot.sound]' if n=='IntegerCostShift.shorten'else'[propext, Classical.choice, Quot.sound]'
    assert "'"+n+"' depends on axioms: "+allowed in t
print('PASS',f,len(ns))
PY
done
