#!/usr/bin/env bash
set -euo pipefail
case "${1:-small}" in
 small) end=100000000 ;;
 all) end=10000000000000 ;;
 *) echo 'usage: bash replay.sh small|all' >&2; exit 2;;
esac
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
work=$(mktemp -d)
echo "Recompiling under $work"
mkdir -p "$work/bmor/lib" "$work/buthe"
cp -R ../buthe/production "$work/buthe/"
cp full.cpp project.cpp check_ap.py verify_products.cpp cross.py verify_tables.py "$work/bmor/"
tar -xzf primesieve-12.9.tar.gz -C "$work/bmor/lib"
cd "$work/bmor"
opts=(-std=c++20 -O3 -Ilib/ps/include)
extra=''
if [[ $(uname -s) == Darwin ]];then
  xinc="$(xcrun --show-sdk-path)/usr/include/c++/v1"
  opts+=(-isystem "$xinc")
  extra="-isystem $xinc"
fi
compiler=${CXX:-c++}
cmake -S lib/ps -B lib/build -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTS=OFF \
  -DBUILD_PRIMESIEVE=OFF -DBUILD_SHARED_LIBS=OFF -DBUILD_STATIC_LIBS=ON \
  -DCMAKE_CXX_FLAGS="-O3 $extra"
cmake --build lib/build --parallel 1
"$compiler" "${opts[@]}" full.cpp lib/build/libprimesieve.a -o full
sed '/^static string fmt/,$d' full.cpp >projection-abi.inc
sed -n '/^static string fmt/,/^}/p;/^static int cell/p' full.cpp >>projection-abi.inc
"$compiler" "${opts[@]}" project.cpp lib/build/libprimesieve.a -o project
"$compiler" "${opts[@]}" verify_products.cpp -o verify_products
./verify_products
python3 check_ap.py >initial.json
./full "$end" production
cmp "production/through-$end.txt" "$here/production/through-$end.txt"
python3 cross.py >cross.log
cmp "cross/AP$end.txt" "$here/cross/AP$end.txt"
if [[ $end == 10000000000000 ]];then
 python3 verify_tables.py
 cmp cross.log "$here/cross.log"
fi
echo "Recomputed, compared, passed through $end"
