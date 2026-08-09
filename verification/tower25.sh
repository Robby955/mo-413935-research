#!/usr/bin/env bash
# Fail-closed threshold-25 tower for the computer-assisted F(15) lower bound.
#
# The mathematical implication is:
#   B_15(25) empty  =>  F(15) >= 27 by the parity law.
#
# This script is deliberately stricter than the original research run.  Every
# child pipeline enables pipefail, every numbered shard must exist, the three
# banked level counts are asserted, large stages are written atomically, and a
# deterministic receipt records the hashes of all surviving artifacts.  The
# final lift is also replayed by full_final_check.py, whose threshold-27
# calibration must find the known C14 extension before its threshold-25 null
# result is accepted.
#
# Needs nauty (geng, labelg), Python 3 with NumPy, and roughly 15 GB of scratch.
# From this directory:
#   PASSES=8 JOBS=16 bash tower25.sh
#
# The cheap corruption control is:
#   bash tower25.sh --self-test

set -Eeuo pipefail
IFS=$'\n\t'
export LC_ALL=C
export OMP_NUM_THREADS=1

cd "$(dirname "$0")"

PASSES=${PASSES:-8}
JOBS=${JOBS:-16}
SORT_TMP=${SORT_TMP:-/tmp}
export PASSES JOBS SORT_TMP

EXPECTED_T12=82502142
EXPECTED_T13=282202131
EXPECTED_T14=1313164

RECEIPT=tower25_receipt.txt
RECEIPT_WORK=${RECEIPT}.work

die() {
  printf 'tower25: %s\n' "$*" >&2
  exit 1
}

on_error() {
  local rc=$?
  printf 'tower25: FAILED rc=%s line=%s command=%q\n' \
    "$rc" "${BASH_LINENO[0]:-unknown}" "${BASH_COMMAND:-unknown}" >&2
  if [[ -e "$RECEIPT_WORK" ]]; then
    printf 'status=FAILED rc=%s line=%s\n' \
      "$rc" "${BASH_LINENO[0]:-unknown}" >> "$RECEIPT_WORK"
  fi
  exit "$rc"
}
trap on_error ERR

require_positive_integer() {
  local name=$1 value=$2
  [[ "$value" =~ ^[1-9][0-9]*$ ]] || die "$name must be a positive integer, got '$value'"
}

require_command() {
  command -v "$1" >/dev/null 2>&1 || die "required command not found: $1"
}

line_count() {
  local value
  value=$(wc -l < "$1")
  printf '%s' "${value//[[:space:]]/}"
}

sha256_file() {
  python3 - "$1" <<'PY'
import hashlib
import sys

h = hashlib.sha256()
with open(sys.argv[1], "rb") as fh:
    for block in iter(lambda: fh.read(1 << 20), b""):
        h.update(block)
print(h.hexdigest())
PY
}

assert_count() {
  local path=$1 expected=$2 label=$3 actual
  [[ -f "$path" ]] || die "$label is missing: $path"
  actual=$(line_count "$path")
  [[ "$actual" == "$expected" ]] || \
    die "$label count mismatch: expected $expected, got $actual ($path)"
}

record_artifact() {
  local label=$1 path=$2 destination=$3
  [[ -f "$path" ]] || die "cannot record missing artifact: $path"
  printf 'artifact=%s path=%s lines=%s sha256=%s\n' \
    "$label" "$path" "$(line_count "$path")" "$(sha256_file "$path")" \
    >> "$destination"
}

require_indexed_files() {
  local directory=$1 prefix=$2 suffix=$3 count=$4 index path
  for ((index=0; index<count; index++)); do
    path="$directory/${prefix}${index}${suffix}"
    [[ -f "$path" ]] || die "missing shard $index/$count: $path"
  done
}

record_indexed_files() {
  local label=$1 directory=$2 prefix=$3 suffix=$4 count=$5 destination=$6
  local index path
  require_indexed_files "$directory" "$prefix" "$suffix" "$count"
  for ((index=0; index<count; index++)); do
    path="$directory/${prefix}${index}${suffix}"
    record_artifact "${label}[${index}]" "$path" "$destination"
  done
}

remove_indexed_files() {
  local directory=$1 prefix=$2 suffix=$3 count=$4 index path
  for ((index=0; index<count; index++)); do
    path="$directory/${prefix}${index}${suffix}"
    [[ ! -e "$path" ]] || rm -- "$path"
  done
}

self_test() {
  local test_dir digest
  test_dir=$(mktemp -d "${TMPDIR:-/tmp}/tower25-self-test.XXXXXX")
  SELF_TEST_DIR=$test_dir
  trap 'find "$SELF_TEST_DIR" -type f -delete 2>/dev/null || true; rmdir "$SELF_TEST_DIR" 2>/dev/null || true' EXIT

  if bash -c 'set -Eeuo pipefail; python3 -c "raise SystemExit(23)" | sort >/dev/null'; then
    die "pipefail corruption control was not detected"
  fi

  printf 'a\nb\n' > "$test_dir/tiny.g6"
  assert_count "$test_dir/tiny.g6" 2 self_test_fixture
  digest=$(sha256_file "$test_dir/tiny.g6")
  [[ "$digest" == "911169ddaaf146aff539f58c26c489af3b892dff0fe283c1c264c65ae5aa59a2" ]] || \
    die "SHA-256 corruption control failed"
  printf 'corruption_control=upstream_pipeline_failure_detected\n'
  printf 'artifact_count_control=PASSED\n'
  printf 'sha256_control=PASSED\n'
  printf 'tower25_self_test=PASSED\n'
}

if [[ ${1:-} == "--self-test" ]]; then
  self_test
  exit 0
fi
[[ $# -eq 0 ]] || die "unknown argument: $1"

require_positive_integer PASSES "$PASSES"
require_positive_integer JOBS "$JOBS"
require_command python3
require_command geng
require_command labelg
require_command sort
python3 - <<'PY'
import numpy
print(f"numpy={numpy.__version__}")
PY

[[ -d "$SORT_TMP" ]] || die "SORT_TMP is not a directory: $SORT_TMP"

# Do not produce a theorem receipt from modified, uncommitted tracked source.
# Large generated levels are intentionally untracked and must remain resumable.
if ! git diff --quiet -- . || ! git diff --cached --quiet -- .; then
  die "verification source is dirty; commit it before the exhaustive run"
fi

: > "$RECEIPT_WORK"
{
  printf 'claim=threshold-25 one-vertex tower for F(15)\n'
  printf 'source_commit=%s\n' "$(git rev-parse HEAD)"
  printf 'source_tree=%s\n' "$(git rev-parse 'HEAD^{tree}')"
  printf 'passes=%s jobs=%s\n' "$PASSES" "$JOBS"
  printf 'python=%s\n' "$(python3 --version 2>&1)"
  printf 'numpy=%s\n' "$(python3 -c 'import numpy; print(numpy.__version__)')"
  printf 'bash=%s\n' "${BASH_VERSION}"
  printf 'geng=%s sha256=%s\n' \
    "$(command -v geng)" "$(sha256_file "$(command -v geng)")"
  printf 'labelg=%s sha256=%s\n' \
    "$(command -v labelg)" "$(sha256_file "$(command -v labelg)")"
  printf 'sort=%s sha256=%s\n' \
    "$(command -v sort)" "$(sha256_file "$(command -v sort)")"
} >> "$RECEIPT_WORK"

###############################################################################
# Complete order-12 threshold layer: geng on all 11-vertex graph classes.

if [[ -f T12_thresh24.g6 ]]; then
  assert_count T12_thresh24.g6 "$EXPECTED_T12" T12
  [[ -f T12_shards.receipt ]] || \
    die "T12 exists without its shard receipt; remove it and regenerate"
else
  mkdir -p T12run24
  # shellcheck disable=SC2016  # variables intentionally expand in the child
  seq 0 63 | xargs -P "$JOBS" -I{} bash -c '
    set -Eeuo pipefail
    KEEP_PREFIX=T12run24/h python3 sample_T.py 11 24 64 "$1" \
      > "T12run24/log_$1.txt" 2>&1
  ' _ {}

  require_indexed_files T12run24 h_m11_t24_ of64.g6 64
  require_indexed_files T12run24 log_ .txt 64
  : > T12_shards.receipt.work
  record_indexed_files T12_output T12run24 h_m11_t24_ of64.g6 64 T12_shards.receipt.work
  record_indexed_files T12_log T12run24 log_ .txt 64 T12_shards.receipt.work

  : > T12_thresh24.g6.work
  for ((r=0; r<64; r++)); do
    cat "T12run24/h_m11_t24_${r}of64.g6" >> T12_thresh24.g6.work
  done
  assert_count T12_thresh24.g6.work "$EXPECTED_T12" T12
  mv -- T12_thresh24.g6.work T12_thresh24.g6
  mv -- T12_shards.receipt.work T12_shards.receipt
  remove_indexed_files T12run24 h_m11_t24_ of64.g6 64
fi
printf '|T12(M<=24)|=%s\n' "$(line_count T12_thresh24.g6)"
record_artifact T12 T12_thresh24.g6 "$RECEIPT_WORK"
[[ ! -f T12_shards.receipt ]] || record_artifact T12_shard_receipt T12_shards.receipt "$RECEIPT_WORK"

###############################################################################
# Order 12 -> 13.  Hash partitioning controls the peak sort volume.  Each pass
# is independently restartable and receives its own worker receipt.

if [[ ! -f T13_thresh24.g6 ]]; then
  mkdir -p t25a
  pass_files=()
  for ((p=0; p<PASSES; p++)); do
    pass_file="T13_pass_${p}.g6"
    pass_receipt="T13_pass_${p}.receipt"
    pass_dir="t25a/pass_${p}"
    pass_files+=("$pass_file")

    if [[ -f "$pass_file" || -f "$pass_receipt" ]]; then
      [[ -f "$pass_file" && -f "$pass_receipt" ]] || \
        die "incomplete checkpoint for T13 pass $p"
      continue
    fi

    mkdir -p "$pass_dir"
    find "$pass_dir" -type f -delete
    export TOWER_PASS=$p TOWER_PASS_DIR=$pass_dir
    # shellcheck disable=SC2016  # variables intentionally expand in the child
    seq 0 $((JOBS-1)) | xargs -P "$JOBS" -I{} bash -c '
      set -Eeuo pipefail
      python3 expand_prune.py T12_thresh24.g6 11 24 /dev/stdout \
        --res "$1" --mod "$JOBS" --K 128 \
        2> "$TOWER_PASS_DIR/log_$1.txt" \
      | labelg -q \
      | python3 hashfilter.py "$PASSES" "$TOWER_PASS" \
      | sort -u -T "$SORT_TMP" > "$TOWER_PASS_DIR/r$1.g6"
    ' _ {}

    require_indexed_files "$pass_dir" r .g6 "$JOBS"
    require_indexed_files "$pass_dir" log_ .txt "$JOBS"
    : > "${pass_receipt}.work"
    record_indexed_files T13_worker "$pass_dir" r .g6 "$JOBS" "${pass_receipt}.work"
    record_indexed_files T13_log "$pass_dir" log_ .txt "$JOBS" "${pass_receipt}.work"

    worker_files=()
    for ((r=0; r<JOBS; r++)); do
      worker_files+=("$pass_dir/r${r}.g6")
    done
    sort -m -u -T "$SORT_TMP" "${worker_files[@]}" > "${pass_file}.work"
    mv -- "${pass_file}.work" "$pass_file"
    record_artifact T13_pass "$pass_file" "${pass_receipt}.work"
    mv -- "${pass_receipt}.work" "$pass_receipt"
    remove_indexed_files "$pass_dir" r .g6 "$JOBS"
    printf 'T13 pass %s/%s complete: %s records\n' \
      "$p" "$PASSES" "$(line_count "$pass_file")"
  done

  sort -m -u -T "$SORT_TMP" "${pass_files[@]}" > T13_thresh24.g6.work
  assert_count T13_thresh24.g6.work "$EXPECTED_T13" T13
  mv -- T13_thresh24.g6.work T13_thresh24.g6
  for pass_file in "${pass_files[@]}"; do
    rm -- "$pass_file"
  done
else
  assert_count T13_thresh24.g6 "$EXPECTED_T13" T13
  for ((p=0; p<PASSES; p++)); do
    [[ -f "T13_pass_${p}.receipt" ]] || \
      die "T13 exists without pass receipt $p; remove it and regenerate"
  done
fi
printf '|T13(M<=24)|=%s\n' "$(line_count T13_thresh24.g6)"
record_artifact T13 T13_thresh24.g6 "$RECEIPT_WORK"
for ((p=0; p<PASSES; p++)); do
  [[ ! -f "T13_pass_${p}.receipt" ]] || \
    record_artifact "T13_pass_receipt[$p]" "T13_pass_${p}.receipt" "$RECEIPT_WORK"
done

###############################################################################
# Order 13 -> 14.

if [[ ! -f T14_thresh25.g6 ]]; then
  mkdir -p t25b
  find t25b -type f -delete
  # shellcheck disable=SC2016  # variables intentionally expand in the child
  seq 0 $((JOBS-1)) | xargs -P "$JOBS" -I{} bash -c '
    set -Eeuo pipefail
    python3 expand_prune.py T13_thresh24.g6 12 25 "t25b/r$1.g6" \
      --res "$1" --mod "$JOBS" --K 128 > "t25b/log_$1.txt" 2>&1
  ' _ {}
  require_indexed_files t25b r .g6 "$JOBS"
  require_indexed_files t25b log_ .txt "$JOBS"
  : > T14_workers.receipt.work
  record_indexed_files T14_worker t25b r .g6 "$JOBS" T14_workers.receipt.work
  record_indexed_files T14_log t25b log_ .txt "$JOBS" T14_workers.receipt.work

  raw_files=()
  for ((r=0; r<JOBS; r++)); do
    raw_files+=("t25b/r${r}.g6")
  done
  cat "${raw_files[@]}" | labelg -q | sort -u -T "$SORT_TMP" \
    > T14_thresh25.g6.work
  assert_count T14_thresh25.g6.work "$EXPECTED_T14" T14
  mv -- T14_thresh25.g6.work T14_thresh25.g6
  mv -- T14_workers.receipt.work T14_workers.receipt
  remove_indexed_files t25b r .g6 "$JOBS"
else
  assert_count T14_thresh25.g6 "$EXPECTED_T14" T14
  [[ -f T14_workers.receipt ]] || \
    die "T14 exists without its worker receipt; remove it and regenerate"
fi
printf '|T14(M<=25)|=%s\n' "$(line_count T14_thresh25.g6)"
record_artifact T14 T14_thresh25.g6 "$RECEIPT_WORK"
[[ ! -f T14_workers.receipt ]] || record_artifact T14_worker_receipt T14_workers.receipt "$RECEIPT_WORK"

###############################################################################
# Order 14 -> 15.  Any output is a contradiction to the reported empty layer.

mkdir -p t25c
find t25c -type f -delete
# shellcheck disable=SC2016  # variables intentionally expand in the child
seq 0 $((JOBS-1)) | xargs -P "$JOBS" -I{} bash -c '
  set -Eeuo pipefail
  python3 expand_prune.py T14_thresh25.g6 13 25 "t25c/r$1.g6" \
    --res "$1" --mod "$JOBS" --K 128 > "t25c/log_$1.txt" 2>&1
' _ {}
require_indexed_files t25c r .g6 "$JOBS"
require_indexed_files t25c log_ .txt "$JOBS"
: > T15_workers.receipt.work
record_indexed_files T15_worker t25c r .g6 "$JOBS" T15_workers.receipt.work
record_indexed_files T15_log t25c log_ .txt "$JOBS" T15_workers.receipt.work

: > T15_raw25.g6.work
for ((r=0; r<JOBS; r++)); do
  cat "t25c/r${r}.g6" >> T15_raw25.g6.work
done
if [[ -s T15_raw25.g6.work ]]; then
  labelg -q T15_raw25.g6.work | sort -u -T "$SORT_TMP" > T15_thresh25.g6.work
  record_artifact T15_nonempty T15_thresh25.g6.work "$RECEIPT_WORK"
  die "T15(M<=25) is nonempty; F(15)=27 is false"
fi
mv -- T15_raw25.g6.work T15_raw25.g6
: > T15_thresh25.g6
mv -- T15_workers.receipt.work T15_workers.receipt
record_artifact T15 T15_thresh25.g6 "$RECEIPT_WORK"
record_artifact T15_worker_receipt T15_workers.receipt "$RECEIPT_WORK"

###############################################################################
# Independent last-level implementation and a positive calibration.

python3 full_final_check.py T14_thresh21.g6 --threshold 27 --require-hit \
  > full_final_check_calibration.txt
grep -q 'hits<=27=[1-9][0-9]*' full_final_check_calibration.txt || \
  die "independent final checker failed its threshold-27 calibration"
record_artifact final_check_calibration full_final_check_calibration.txt "$RECEIPT_WORK"

mkdir -p full_final_check_logs
find full_final_check_logs -type f -delete
# shellcheck disable=SC2016  # variables intentionally expand in the child
seq 0 $((JOBS-1)) | xargs -P "$JOBS" -I{} bash -c '
  set -Eeuo pipefail
  python3 full_final_check.py T14_thresh25.g6 --threshold 25 \
    --res "$1" --mod "$JOBS" > "full_final_check_logs/log_$1.txt"
' _ {}
require_indexed_files full_final_check_logs log_ .txt "$JOBS"

seen_total=0
for ((r=0; r<JOBS; r++)); do
  log="full_final_check_logs/log_${r}.txt"
  grep -q 'hits<=25=0' "$log" || die "independent final check found a hit in shard $r"
  seen=$(sed -n 's/.* seen=\([0-9][0-9]*\) .*/\1/p' "$log")
  [[ "$seen" =~ ^[0-9]+$ ]] || die "could not parse seen count from $log"
  seen_total=$((seen_total + seen))
done
[[ "$seen_total" == "$EXPECTED_T14" ]] || \
  die "independent final-check coverage mismatch: expected $EXPECTED_T14, got $seen_total"
record_indexed_files final_check full_final_check_logs log_ .txt "$JOBS" "$RECEIPT_WORK"
printf 'independent_final_check_seen=%s hits=0\n' "$seen_total" >> "$RECEIPT_WORK"

printf 'status=PASSED\n' >> "$RECEIPT_WORK"
mv -- "$RECEIPT_WORK" "$RECEIPT"
printf 'T15(M<=25)=EMPTY\n'
printf 'independent_final_check=PASSED\n'
printf 'receipt=%s sha256=%s\n' "$RECEIPT" "$(sha256_file "$RECEIPT")"
printf 'TOWER25_DONE\n'
