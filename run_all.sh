#!/usr/bin/env bash
# Reproduce every computer check of the paper "The Ramsey number of a hexagon with k pendant
# edges at one vertex is 2k+5 for even k >= 4".  The proofs in the paper use none of these.
#
#   bash run_all.sh            # all checks except the slow one (a few minutes)
#   bash run_all.sh --full     # also the search of Lemma 4.1 at k = 4 without the proof's structure (4-8 minutes)
#
# Environment:  PYTHON (default: python3, needs `pip install -r requirements.txt`)
#               DRAT_TRIM (default: drat-trim on PATH; if absent, proofs are written but not checked)
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
DT=${DRAT_TRIM:-$(command -v drat-trim || true)}
R=results; CERT=certificates
mkdir -p "$R" "$CERT"

START=$(date +%s)
echo "== environment" | tee "$R/environment.txt"
{ $PY --version; $PY -c "import pysat; print('python-sat', pysat.__version__)"; uname -sm
  (sysctl -n machdep.cpu.brand_string 2>/dev/null || grep -m1 'model name' /proc/cpuinfo 2>/dev/null || true); } | tee -a "$R/environment.txt"

echo "== Lemma 2.2: exhaustive enumeration"
for mn in "7 5" "8 5" "8 6" "6 4" "6 5" "7 4"; do $PY src/lemma22_enum.py $mn; done | tee "$R/lemma22_enum.txt"

echo "== b(C6,C6) <= 6: exhaustive enumeration (no SAT)"
for mn in "5 5" "6 5" "5 6" "6 6"; do $PY src/bip_enum.py $mn; done | tee "$R/bip_enum.txt"
$PY src/k55_classes.py | tee "$R/k55_classes.txt"

echo "== fixed instances: CNF + DRAT (CaDiCaL 1.5.3)"
$PY src/certs.py "$CERT" | tee "$R/certificates.txt"
if [ -n "$DT" ]; then
  echo "== drat-trim"
  for f in "$CERT"/*.drat; do
    n=${f%.drat}
    printf '%s: ' "$(basename "$n")"
    { "$DT" "$n.cnf" "$f" -t 600 2>&1 || true; } | tr '\r' '\n' | grep -aE '^s (VERIFIED|NOT VERIFIED)$' || echo "no verdict"
  done | tee "$R/drat_trim.txt"
  # negative controls: both must print "s NOT VERIFIED"
  head -c 1500 "$CERT/bip_6_5.drat" > "$CERT/control_truncated.drat"
  # (drat-trim exits with status 1 when a proof is rejected, so its status is ignored here)
  { printf 'control, truncated proof of bip_6_5: '
    { "$DT" "$CERT/bip_6_5.cnf" "$CERT/control_truncated.drat" 2>&1 || true; } | tr '\r' '\n' | grep -aE '^s '
    printf 'control, proof of bip_6_5 checked against bip_5_5: '
    { "$DT" "$CERT/bip_5_5.cnf" "$CERT/bip_6_5.drat" 2>&1 || true; } | tr '\r' '\n' | grep -aE '^s '
  } | tee -a "$R/drat_trim.txt"
  rm -f "$CERT/control_truncated.drat"
  if grep -E '^(bal|bip|lemB)' "$R/drat_trim.txt" | grep -qv ': s VERIFIED$'; then
    echo "WARNING: some proof was not verified; see $R/drat_trim.txt"
  fi
else
  echo "drat-trim not found; set DRAT_TRIM to check the proofs" | tee "$R/drat_trim.txt"
fi

echo "== Lemma 3.1: exact SAT encoding, and controls"
for k in 2 4 6 8 10; do $PY src/c6k.py bal $k; done | tee "$R/lemma31.txt"
$PY src/sanity.py | tee -a "$R/lemma31.txt"

echo "== Lemma 4.1: ingredients of the proof"
for k in 4 5 6; do for m in proof-redv proof proof-noiii proof-noii; do
  $PY src/c6k.py unbal $k $m | tail -n 1; done; done | tee "$R/lemma41_ingredients.txt"

echo "== search split by maximum colour degree r (CaDiCaL 1.5.3 and Glucose 4.1)"
{
  for sv in cadical153 glucose4; do for r in 6 7 8 9 10 11 12; do $PY src/rsplit.py 4 $r $sv; done; done
  for r in 6 7; do $PY src/rsplit.py 4 $r cadical153 12; done
  for sv in cadical153 glucose4; do for r in 5 6 7 8 9; do $PY src/rsplit.py 2 $r $sv 10; done; done
  for r in 4 5 6 7 8; do $PY src/rsplit.py 2 $r cadical153 9; done
} | tee "$R/rsplit.txt"

echo "== Lemma 2.5: the lower-bound colouring"
for k in 2 4 6 8; do $PY src/c6k.py lower $k; done | tee "$R/lemma25.txt"

echo "== ex(K_{6,6}, C6)"
$PY src/exC6.py 6 6 | tee "$R/exC6.txt"

if [ "${1:-}" = "--full" ]; then
  echo "== Lemma 4.1 at k = 4, every monochromatic C6^4 forbidden lazily (4-8 minutes)"
  $PY src/c6k.py unbal 4 full | tail -n 1 | tee "$R/lemma41_full_k4.txt"
fi

echo "== compressing certificates"
gzip -9 -n -f "$CERT"/*.cnf "$CERT"/*.drat   # -n: no name/timestamp, so reruns give identical files
echo "total wall-clock time: $(( $(date +%s) - START )) s" | tee -a "$R/environment.txt"
echo "done; outputs are in $R/"
