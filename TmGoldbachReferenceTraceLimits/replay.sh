#!/bin/bash
set -eu
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_sequences.py
lean --version |grep -F 4.36.0
: "${LEAN_PATH:?Supply the absolute locked Mathlib search path}"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -R lean "$tmp/src"
cp order.txt "$tmp/"
if [ "${1:-local}" = reference ];then
  : "${GOLDBACH_REPO:=$PWD/../../goldbach-work}"
  python3 -B - "$tmp/src" "$GOLDBACH_REPO" <<'PY'
from pathlib import Path as P
from hashlib import sha256
import json,sys,subprocess as sp
e=json.load(open('reference.json'))
x=sp.check_output(['git','-C',sys.argv[2],'show',e['commit']+':'+e['file']])
assert sha256(x).hexdigest()==e['sha256']
f=P(sys.argv[1])/P(e['file']).relative_to('lean');f.parent.mkdir(parents=True,exist_ok=True)
with f.open('xb')as w:w.write(x)
PY
  echo 'Conjectures/Goldbach/TmGoldbach17BlankSearch' >>"$tmp/order.txt"
  echo 'TraceReference' >>"$tmp/order.txt"
fi
cd "$tmp/src"
export LEAN_PATH="$PWD:$LEAN_PATH"
while IFS= read -r f;do
  echo "Checking $f"
  flags=(-j1 -s400000 -M6800 -DElab.async=false -DmaxHeartbeats=4000000 -DmaxRecDepth=16384)
  case "$f" in
   Conjectures/*|TraceReference) ;;
   *) flags+=(-DautoImplicit=false -DrelaxedAutoImplicit=false);;
  esac
  lean "${flags[@]}" -o "$f.olean" "$f.lean" >"$f.log" 2>&1||{ head -18 "$f.log";exit 1; }
  if grep -qE 'error:|uses .sorry.|sorryAx' "$f.log";then exit 1;fi
  python3 -B - "$f" <<'PY'
import re,sys
f=sys.argv[1];s=open(f+'.lean').read();g=' '.join(open(f+'.log').read().split())
pairs=dict(re.findall(r"'(\S+)' depends on axioms: \[([^\]]+)\]",g))
expected=set(re.findall(r'^#print axioms (\S+)',s,re.M))
assert set(pairs)==expected
assert all(set(x.split(', ')) <= {'propext','Classical.choice','Quot.sound'} for x in pairs.values())
if expected:print('PASS',len(expected),'axiom reports')
PY
done <../order.txt
echo PASS
