#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
: "${LEAN_PATH:?Provide the locked Mathlib environment}"
lean --version|grep -F '4.36.0'
mode=${1:-base}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp cases.py "$tmp"/; (cd "$tmp" && python3 -B cases.py >scan)
cmp -s cases.json "$tmp/cases.json" || exit 1
cp classes.py "$tmp"/; (cd "$tmp" && python3 -B classes.py >scan-classes)
cmp -s classes.json "$tmp/classes.json" || exit 1
cp lean/*.lean "$tmp/"
if [ "$mode" = gt ];then
 : "${GOLDBACH_REPO:=$PWD/../../goldbach-work}"
 python3 -B extract_gt.py "$GOLDBACH_REPO" "$tmp" >"$tmp/order"
fi
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
compile() {
 local name="$1"
 echo "Checking $name"
 local opts=(-DmaxHeartbeats=4000000)
 if [[ "$name" == Neighbor* ]];then opts=(-DmaxHeartbeats=4000000 -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true);fi
 lean -j1 -s420000 -M6800 -DElab.async=false "${opts[@]}" -DmaxRecDepth=8192 -o "$name.olean" "$name.lean" >"$name.log" 2>&1||{ head -20 "$name.log";exit 1; }
 if grep -E -q 'sorryAx|uses .sorry.|error:' "$name.log";then exit 1;fi
}
compile NeighborGridSharp
compile NeighborGridFactors
compile NeighborGridClasses
compile NeighborGridPacking
if [ "$mode" = gt ];then
 while read -r f;do compile "$f";done <order
 compile NeighborGridGT
fi
echo '#print axioms Conjectures.Goldbach.NeighborPrimeGridCriterion' >>NeighborPrimeGridCriterion.lean
compile NeighborPrimeGridCriterion
python3 -B - <<'PY'
import pathlib,re
for l in pathlib.Path('.').glob('Neighbor*.log'):
 s=' '.join(l.read_text().split())
 names=re.findall(r'^#print axioms (\S+)',l.with_suffix('.lean').read_text(),re.M)
 assert names and all("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in s for n in names)
 print('PASS',l.stem,len(names))
PY
