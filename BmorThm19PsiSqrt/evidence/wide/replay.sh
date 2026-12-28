#!/usr/bin/env bash
# Run from anywhere. Supply full to rebuild both long computations.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
joint=$(cd "$here/../Joint" && pwd)
mode=${1:-check}
out=$(mktemp -d)
echo "Scratch directory $out"
cd "$out"
mkdir -p medium stronger broad ramp/ap aggregate buthe/cross-early
cp "$here"/broad/*.cpp "$here"/broad/*.inc "$here"/broad/*.py broad/
cp "$here"/ramp/ap/*.cpp "$here"/ramp/ap/*.py ramp/ap/
cp "$here"/ramp/log.inc ramp/
cp "$here"/aggregate/*.log aggregate/
cp "$joint"/medium/fastfold.inc "$joint"/medium/portable.* medium/
cp "$joint"/stronger/short{0,map}.cpp stronger/
cp "$joint"/buthe/cross-early/through-8000000000.txt buthe/cross-early/
cc=${CXX:-c++}
args=(-std=c++20 -O3 -march=native -Imedium)
if [[ $(uname -s) == Darwin ]];then args+=(-isystem "$(xcrun --show-sdk-path)/usr/include/c++/v1");fi
compile(){
 local path="$1" src="$1.cpp";shift
 if [[ ${PORTABLE:-0} == 1 || ! $(uname -m) =~ ^(arm64|aarch64)$ ]];then
   python3 medium/portable.py "$src" "$path-ref.cpp"
   src="$path-ref.cpp"
 fi
 "$cc" "${args[@]}" "$src" "$@" -o "$path"
}
"$cc" "${args[@]}" ramp/ap/tail.cpp -o ramp/ap/higher
ramp/ap/higher >ramp/ap/powers.csv
cmp ramp/ap/powers.csv "$here/ramp/ap/powers.csv"
compile broad/broad
case "$mode" in
 check)
  cp -R "$here"/ramp/ap/work ramp/ap/
  broad/broad 0 10000000 broad/check >broad/check.log
  cmp broad/check/through-10000000.txt "$here"/broad/zone0/through-10000000.txt
  ;;
 full)
  for i in 0 1 2;do
   broad/broad "$i" 8000000000 "broad/zone$i" >"broad/zone$i.log"
   cmp "broad/zone$i/through-8000000000.txt" "$here/broad/zone$i/through-8000000000.txt"
  done
  python3 broad/verify.py
  cmp broad/audit-final/projection.json "$here"/broad/audit-final/projection.json
  compile stronger/short0
  compile stronger/shortmap
  stronger/short0 0 8000000000 stronger/fine0 >stronger/fine0.log
  for i in 1 2;do stronger/shortmap "$i" 8000000000 "stronger/m$i" >"stronger/m$i.log";done
  python3 broad/cross.py
  mkdir lib
  tar -xzf "$joint/primesieve-12.9.tar.gz" -C lib
  cmake -S lib/ps -B lib/build -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTS=OFF \
    -DBUILD_PRIMESIEVE=OFF -DBUILD_SHARED_LIBS=OFF -DBUILD_STATIC_LIBS=ON \
    -DCMAKE_CXX_COMPILER="$cc" -DCMAKE_CXX_FLAGS="-march=native"
  cmake --build lib/build --parallel 1
  compile ramp/ap/resolve -Ilib/ps/include lib/build/libprimesieve.a
  ramp/ap/resolve 10000000000000 ramp/ap/work >ramp/ap/work.log
  cmp ramp/ap/work/through-10000000000000.txt "$here"/ramp/ap/work/through-10000000000000.txt
  ;;
 *) echo "choose check or full" >&2;exit 2;;
esac
python3 ramp/ap/merge.py final
cmp ramp/ap/joined.csv "$here"/ramp/ap/joined.csv
cmp ramp/ap/totals.csv "$here"/ramp/ap/totals.csv
echo "PASS $mode"
