#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
: "${GOLDBACH_REPO:=$PWD/../../goldbach-work}"
: "${LEAN_PATH:?Use the absolute locked Mathlib paths}"
lean --version |grep -F 4.36.0
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B - "$tmp" "$GOLDBACH_REPO" <<'PY'
import sys,subprocess,json,hashlib,shutil
from pathlib import Path as P
o=P(sys.argv[1]);repo=P(sys.argv[2])
up=json.load(open('dependency.json'));z=json.load(open('statement.json'))
bb=subprocess.check_output(['git','-C',str(repo),'show',up['commit']+':'+up['file']])
assert hashlib.sha256(bb).hexdigest()==up['sha256']
dep=o/P(up['file']).relative_to('lean');dep.parent.mkdir(exist_ok=True,parents=True);dep.write_bytes(bb)
entry=P('lean/OptimalRayThreshold.lean')
assert hashlib.sha256(entry.read_bytes()).hexdigest()==json.load(open('preflight.json'))['source_sha256']
assert hashlib.sha256(z['statement'].encode()).hexdigest()==z['statement_sha256']
assert 'theorem '+z['module']+' : ('+z['statement']+') := by' in entry.read_text()
shutil.copyfile(entry,o/'OptimalRayThreshold.lean')
shutil.copyfile('Audit.lean',o/'Audit.lean')
shutil.copyfile('examples.py',o/'examples.py')
shutil.copyfile('examples.json',o/'expected.json')
PY
cd "$tmp"
export LEAN_PATH="$PWD:$LEAN_PATH"
python3 -B examples.py
cmp expected.json examples.json
for f in Conjectures/Goldbach/PrimitiveGainDivisor OptimalRayThreshold Audit;do
 echo "START $f"
 lean -j1 -s400000 -M6800 -DElab.async=false -DmaxHeartbeats=4000000 -DmaxRecDepth=16384 -o "$f.olean" "$f.lean" >"$f.log" 2>&1||{ head -20 "$f.log";exit 1; }
 if grep -Eq 'error:|sorryAx|uses .sorry.' "$f.log";then exit 1;fi
 echo "PASS $f"
done
python3 -B - <<'PY'
import re
s=' '.join(open('Audit.log').read().split())
ns=re.findall(r'^#print axioms (\S+)',open('Audit.lean').read(),re.M)
tab=dict(re.findall(r"'(\S+)' depends on axioms: \[([^\]]+)\]",s))
assert len(tab)==len(ns)==51 and set(ns)==set(tab)
assert all(set(v.split(', '))<={'propext','Classical.choice','Quot.sound'}for v in tab.values())
print('PASS',len(tab),'axiom reports')
PY
