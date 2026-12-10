#!/usr/bin/env bash
# Builds ffi/build/: libcompliance.so plus every shared library it needs, loadable via ctypes.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$here")"
out="$here/build"
cd "$root"

lake build ComplianceDeploy:shared @compliance_examples/ComplianceExamples:shared
prefix="$(lean --print-prefix)"

mkdir -p "$out"
cp -u .lake/build/lib/libcompliance__deploy_ComplianceDeploy.so "$out/"
cp -u ../.lake/build/lib/libcompliance__examples_ComplianceExamples.so "$out/"
cp -u "$prefix/lib/lean/libleanshared.so" "$out/"

cc -shared -fPIC -O2 -I"$prefix/include" "$here/shim.c" \
  -L"$out" -lcompliance__deploy_ComplianceDeploy -lcompliance__examples_ComplianceExamples \
  -lleanshared -Wl,-rpath,'$ORIGIN' -o "$out/libcompliance.so"

echo "$out/libcompliance.so"
