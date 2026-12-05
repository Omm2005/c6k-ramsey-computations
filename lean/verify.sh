#!/usr/bin/env bash
# Rebuild the Lean formalization of R(C6^k) = 2k+5 and check it.
#
#   bash verify.sh            build, scan sources, check axioms, replay the kernel
#   bash verify.sh --nanoda   also re-check the main results with the external
#                            type checker nanoda (needs leanexport and nanoda_bin,
#                            both shipped with the Lean 4.35.0 toolchain)
#
# A fresh clone needs the Mathlib build cache first:  lake exe cache get
set -euo pipefail
cd "$(dirname "$0")"
BIN=$(dirname "$(elan which lean)")   # toolchain bin: leanchecker, leanexport, nanoda_bin

fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== 1. lake build (library + Checks.Sanity + Checks.Axioms)"
lake build 2>&1 | tee build.log | grep -E "error|Build completed" || true
grep -q "Build completed successfully" build.log || fail "lake build"

echo "== 2. no sorry, axiom declarations or unchecked code in the sources"
if grep -rnE '\b(sorry|native_decide|bv_decide|decide\s*\+kernel|ofReduceBool)\b|@\[(implemented_by|extern)|^\s*(private\s+)?(axiom|unsafe|opaque)\b|set_option\s+(debug|trust)' \
    RamseyHexagon Checks RamseyHexagon.lean; then
  fail "forbidden construct found"
fi
grep -q "declaration uses 'sorry'" build.log && fail "sorry in build log"

echo "== 3. axioms of every result in RamseyHexagon/Paper.lean"
# Checks/Axioms.lean wraps each `#print axioms` in `#guard_msgs`, so step 1 already failed if
# any listed result depends on an axiom other than propext, Classical.choice, Quot.sound.
n=$(grep -c "^#guard_msgs in" Checks/Axioms.lean)
echo "   $n results checked by #guard_msgs: only [propext, Classical.choice, Quot.sound]"

echo "== 4. leanchecker: replay every project declaration through the Lean kernel"
# One module at a time: leanchecker checks the modules it is given (and, for a library root
# such as `RamseyHexagon`, all modules below it) in parallel, and each one loads its imports,
# which needs too much memory on an 8 GB machine. The root file RamseyHexagon.lean only
# imports other modules and declares nothing, so it is skipped.
for f in RamseyHexagon/*.lean Checks/*.lean; do
  m=$(echo "${f%.lean}" | tr / .)
  printf '   %-32s ' "$m"
  if lake env "$BIN/leanchecker" "$m"; then echo ok; else fail "leanchecker $m"; fi
done

if [ "${1:-}" = "--nanoda" ]; then
  echo "== 5. nanoda: independent type checker on an export of the main results"
  decls="RamseyHexagon.Paper.theorem_1_1 RamseyHexagon.Paper.theorem_1_1_all
    RamseyHexagon.Paper.corollary_1_2_conjecture_4_1_false
    RamseyHexagon.Paper.corollary_1_2_conjecture_4_2_false RamseyHexagon.Paper.lemma_2_5
    RamseyHexagon.Paper.remark_4_2 RamseyHexagon.Paper.remark_4_3_k2"
  # shellcheck disable=SC2086
  lake env "$BIN/leanexport" RamseyHexagon -- $decls > export.ndjson
  cat > nanoda.json <<EOF
{ "export_file_path": "export.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true, "string_extension": true,
  "pp_declars": ["RamseyHexagon.Paper.theorem_1_1"], "pp_to_stdout": true,
  "print_success_message": true }
EOF
  # Prints Theorem 1.1 as nanoda checked it and the axioms in the export, then
  # "Checked N declarations with no errors".
  "$BIN/nanoda_bin" nanoda.json
fi
echo "ALL CHECKS PASSED"
