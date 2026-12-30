#!/bin/sh
set -eu
: "${MATHPKG:?Set the local pinned packages directory}"
: "${LEANBIN:?Set the Lean 4.24.0 executable}"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_PACKAGE LEAN_PLUGIN_PATH LEAN_OPTIONS
LEAN_PATH="$PWD/${BUILD:-build}/lib"
for PKG in "$MATHPKG"/*; do
    if [ -d "$PKG/.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$PKG/.lake/build/lib/lean"; fi
done
export LEAN_PATH LEAN_NUM_THREADS=1
"$LEANBIN" -j1 "$@"
