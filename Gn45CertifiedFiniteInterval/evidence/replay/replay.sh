#!/bin/bash
set -eu
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
if true;then
  : "${LEAN_PATH:?load the locked Mathlib environment first}"
  lean --version | grep -F 4.36.0
  for path in ../PanRoutes ../MeanSquare ../GN45 ../IntegerTests;do (cd "$path" && shasum -a 256 -c SHA256SUMS);done
  cp -R ../PanRoutes/lean "$work/src"
  cp ../MeanSquare/*.lean ../GN45/lean/*.lean ../IntegerTests/*.lean lean/*.lean "$work/src/"
  { cat ../MeanSquare/needs.txt; printf '%s\n' PanRare.lean GoldbachMean.lean EulerCert.lean GoldbachEuler.lean; cat ../GN45/modules.txt;printf '%s\n' StrictRootTest.lean CountCertificate.lean; cat modules.txt; } >"$work/modules.txt"
  (
    cd "$work/src"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while IFS= read -r f;do
      echo "Checking $f"
      lean -j1 -s460000 -M7800 -DElab.async=false -DmaxHeartbeats=4000000 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -DmaxSynthPendingDepth=3 -o "${f%.lean}.olean" "$f" >"${f%.lean}.log" 2>&1 || { tail -50 "${f%.lean}.log";exit 1; }
      if grep -Eq "sorryAx|uses .sorry." "${f%.lean}.log";then exit 1;fi
      grep 'depends on axioms' "${f%.lean}.log" || true
    done <../modules.txt
  )
fi
