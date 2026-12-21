#!/usr/bin/env bash

set -euo pipefail
unset CDPATH

script_path=$(realpath -e -- "${BASH_SOURCE[0]}")
script_dir=$(dirname -- "$script_path")
source "$script_dir/solver_env.sh"
validation_root=$(cd -P -- "$script_dir/.." && pwd -P)
repo_root=$(cd -P -- "${HOLSMT_ROOT:-$script_dir/../../..}" && pwd -P)
export HOLSMT_ROOT="$repo_root"
out_dir="$validation_root/.holsmt-ci"
include_docker=false
clean_first=true
allow_unsupported_z3=false
supported_z3_versions="4.11.2 4.12.4 4.13.0 4.14.1 4.15.3"

usage() {
  cat <<'EOF'
Usage: tools/run_holsmt_tests.sh [options]

Runs the local HolSmt test contract from the repository root.

Options:
  --out-dir DIR       Write conformance outputs under DIR
                      (default: validation checkout/.holsmt-ci)
  --no-clean          Do not run Holmake cleanAll before building test targets
  --allow-unsupported-z3
                      Run even when z3 is outside the supported version matrix
  --include-docker   Also run the Docker selftest matrix from src/HolSmt/README
  -h, --help         Show this help

The full gate requires Z3 for its proof and conformance phases. It uses
HOL4_Z3_EXECUTABLE, or Z3 if the primary setting is unset. An empty or absent
selection defaults to z3 on PATH, including for the sharded selftest step.
Use tools/run_selftest.sh directly to run with Z3 disabled.
EOF
}

die() {
  printf 'run_holsmt_tests.sh: %s\n' "$*" >&2
  exit 1
}

is_supported_z3_version() {
  local output=$1
  local major minor patch

  if [[ "$output" =~ Z3[[:space:]]version[[:space:]]([0-9]+)\.([0-9]+)\.([0-9]+) ]]; then
    major=${BASH_REMATCH[1]}
    minor=${BASH_REMATCH[2]}
    patch=${BASH_REMATCH[3]}

    case "$major.$minor.$patch" in
      4.11.2|4.12.4|4.13.0|4.14.1|4.15.3) return 0 ;;
    esac
  fi

  return 1
}

z3_version_number() {
  local output=$1
  if [[ "$output" =~ Z3[[:space:]]version[[:space:]]([0-9]+\.[0-9]+\.[0-9]+) ]]; then
    printf '%s\n' "${BASH_REMATCH[1]}"
    return 0
  fi
  return 1
}

resolve_executable() {
  local name=$1
  local value=$2
  if [[ "$value" != */* ]]; then
    value=$(type -P -- "$value") || die "$name is not on PATH"
  fi
  [[ "$value" = /* ]] || value="$PWD/$value"
  [ -f "$value" ] && [ -x "$value" ] || die "$name is not executable: $value"
  printf '%s\n' "$value"
}

discover_z3_versions() {
  local candidate existing output path_dir search_dir version
  local -a candidates=() path_dirs=() search_dirs=()

  add_z3_search_dir() {
    local dir=$1
    [ -n "$dir" ] || return 0
    [ -d "$dir" ] || return 0
    for existing in "${search_dirs[@]}"; do
      [ "$existing" = "$dir" ] && return 0
    done
    search_dirs+=("$dir")
  }

  detected_z3_matrix_versions=()
  z3_matrix_args=()

  if [ -n "${HOME:-}" ]; then
    add_z3_search_dir "$HOME/.local/bin"
  fi
  IFS=: read -r -a path_dirs <<< "${PATH:-}"
  for path_dir in "${path_dirs[@]}"; do
    add_z3_search_dir "$path_dir"
  done

  for search_dir in "${search_dirs[@]}"; do
    while IFS= read -r candidate; do
      candidates+=("$candidate")
    done < <(find -H "$search_dir" -maxdepth 1 -xtype f -executable \
      -name 'z3-[0-9]*' | sort)
  done

  for candidate in "${candidates[@]}"; do
    output=$("$candidate" -version 2>&1 || true)
    version=$(z3_version_number "$output" || true)
    [ -n "$version" ] || continue
    is_supported_z3_version "$output" || continue
    if [[ " ${detected_z3_matrix_versions[*]} " == *" $version "* ]]; then
      continue
    fi
    detected_z3_matrix_versions+=("$version")
    z3_matrix_args+=(--z3 "$version:$candidate")
  done
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --out-dir)
      [ "$#" -ge 2 ] || die "--out-dir requires an argument"
      out_dir=$2
      shift 2
      ;;
    --include-docker)
      include_docker=true
      shift
      ;;
    --no-clean)
      clean_first=false
      shift
      ;;
    --allow-unsupported-z3)
      allow_unsupported_z3=true
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "unknown option: $1"
      ;;
  esac
done

[ -x "$repo_root/bin/Holmake" ] || die "bin/Holmake is missing or not executable; build HOL first"
[ -x "$repo_root/bin/hol" ] || die "bin/hol is missing or not executable; build HOL first"

anchor_solver_path
use_legacy_solver_settings
export HOL4_Z3_EXECUTABLE="${HOL4_Z3_EXECUTABLE:-z3}"
z3_path=$(resolve_executable HOL4_Z3_EXECUTABLE "$HOL4_Z3_EXECUTABLE")
for solver_var in HOL4_Z3_EXECUTABLE HOL4_CVC_EXECUTABLE HOL4_CSDP_EXECUTABLE HOL4_YICES_EXECUTABLE; do
  prepare_solver_executable "$solver_var" || die "cannot prepare $solver_var"
done
for solver_var in HOL4_CVC5_EXECUTABLE "${!HOLSMT_Z3_@}"; do
  value=${!solver_var-}
  case "$value" in
    ""|/*) ;;
    */*) export "$solver_var=$PWD/$value" ;;
    *) if resolved=$(type -P -- "$value"); then export "$solver_var=$resolved"; fi ;;
  esac
done
[[ "$out_dir" = /* ]] || out_dir="$PWD/$out_dir"
if [ -n "${OUT_DIR:-}" ] && [[ "$OUT_DIR" != /* ]]; then
  export OUT_DIR="$PWD/$OUT_DIR"
fi
cd "$repo_root"

z3_version_output=$("$HOL4_Z3_EXECUTABLE" -version 2>&1 || true)
z3_version=$(z3_version_number "$z3_version_output" || true)
if ! is_supported_z3_version "$z3_version_output"; then
  if "$allow_unsupported_z3"; then
    printf 'Warning: unsupported Z3 version for HolSmt checked proof tests: %s\n' "$z3_version_output" >&2
  else
    die "unsupported Z3 version for HolSmt checked proof tests: ${z3_version_output:-unknown}. Supported versions are ${supported_z3_versions}. Set HOL4_Z3_EXECUTABLE to a supported z3 or pass --allow-unsupported-z3."
  fi
fi

run() {
  printf '\n==> %s\n' "$1"
  local name=$1
  shift
  if "$@"; then
    printf 'PASS: %s\n' "$name"
  else
    local exit_code=$?
    printf 'FAIL: %s (exit %s)\n' "$name" "$exit_code" >&2
    failed_steps+=("$name (exit $exit_code)")
    overall_status=1
  fi
}

run_in_dir() {
  printf '\n==> %s\n' "$1"
  local name=$1
  shift
  local dir=$1
  shift
  if (cd "$dir" && "$@"); then
    printf 'PASS: %s\n' "$name"
  else
    local exit_code=$?
    printf 'FAIL: %s (exit %s)\n' "$name" "$exit_code" >&2
    failed_steps+=("$name (exit $exit_code)")
    overall_status=1
  fi
}

run_complete_conformance_contract() {
  local report=$1
  shift
  local exit_code=0

  "$@" || exit_code=$?
  if [ "$exit_code" -eq 0 ]; then
    return 0
  fi

  python3 - "$report" <<'PY'
import json
import pathlib
import sys

report = pathlib.Path(sys.argv[1])
try:
    summary = json.loads(report.read_text(encoding="utf-8"))["summary"]
except (OSError, KeyError, TypeError, ValueError) as error:
    raise SystemExit(f"cannot validate complete-conformance report {report}: {error}")

unexpected = summary.get("unexpected_regression_count")
infrastructure = summary.get("infrastructure_error_count")
if unexpected != 0 or infrastructure != 0:
    raise SystemExit(
        "complete conformance has blocking results: "
        f"unexpected_regression_count={unexpected!r}, "
        f"infrastructure_error_count={infrastructure!r}"
    )

print(
    "Complete conformance has no unexpected regressions or infrastructure "
    f"errors; preserving {summary.get('red_obligation_count', 0)} catalogued "
    "red obligations as non-blocking baseline evidence."
)
PY
}

parser_out="$out_dir/conformance/parser"
z3_out="$out_dir/conformance/z3"
typecheck_out="$out_dir/conformance/typecheck"
z3_tac_out="$out_dir/conformance/z3-tac"
complete_out="$out_dir/complete-conformance"
overall_status=0
failed_steps=()

printf 'Using HOL4_Z3_EXECUTABLE=%s\n' "$HOL4_Z3_EXECUTABLE"
printf 'Using %s\n' "$z3_version_output"

if "$clean_first"; then
  run "Clean HolSmt generated targets" \
    bin/Holmake -C src/HolSmt cleanAll
  run "Clean HolSmt selftest generated targets" \
    bin/Holmake -C src/HolSmt/tests cleanAll
fi

run "Build HolSmt test binaries and conformance drivers" \
  bin/Holmake -C src/HolSmt
run "Build HolSmt selftest" \
  bin/Holmake -C src/HolSmt/tests selftest.exe

run "Build real SOS/CSDP selftest" \
  bin/Holmake -C src/real selftest_sos.exe

# Run the functional selftest sharded across fresh, heap-capped processes.
# A single unsharded run reaches >200 GB RSS and is OOM-killed on a
# memory-capped runner (masquerading as a skipped/failed verification), so
# the whole-suite ./selftest.exe is never run here.  --no-build: the build
# steps above already produced smtreplayheap + tests/selftest.exe.
run "Run HolSmt SML selftest (sharded)" \
  "$script_dir/run_selftest.sh" --no-build

run_in_dir "Run real SOS/CSDP selftest" src/real \
  ./selftest_sos.exe

run "Run HolSmt Python tool unit tests" \
  env PYTHONPATH="$validation_root${PYTHONPATH:+:$PYTHONPATH}" \
    python3 -m unittest \
    tools.tests.test_audit_proof_completeness \
    tools.tests.test_audit_coverage_manifest \
    tools.tests.test_generate_complete_corpus \
    tools.tests.test_generate_smtlib_coverage \
    tools.tests.test_record_z3_proof_corpus \
    tools.tests.test_run_conformance_suite \
    tools.tests.test_run_selftest \
    tools.tests.test_z3_version_contract

coverage_json="$script_dir/coverage/smtlib_coverage.json"
coverage_markdown="$script_dir/coverage/SMTLIB_COVERAGE.md"
coverage_json_before=$(git hash-object "$coverage_json")
coverage_markdown_before=$(git hash-object "$coverage_markdown")

run "Regenerate release coverage report" \
  python3 "$script_dir/coverage/generate_smtlib_coverage.py" --release

check_generated_coverage_unchanged() {
  local coverage_json_after coverage_markdown_after
  coverage_json_after=$(git hash-object "$coverage_json")
  coverage_markdown_after=$(git hash-object "$coverage_markdown")
  [ "$coverage_json_before" = "$coverage_json_after" ] &&
    [ "$coverage_markdown_before" = "$coverage_markdown_after" ]
}

run "Check generated coverage files are unchanged" \
  check_generated_coverage_unchanged

run "Audit coverage manifest" \
  python3 "$script_dir/coverage/audit_coverage_manifest.py" --enforce

run "Run parser conformance corpus" \
  python3 "$script_dir/run_conformance_suite.py" \
    --out "$parser_out" \
    --no-default-suite \
    --corpus-dir "$script_dir/conformance-corpus/v1" \
    --mode parser-only

run "Run Z3 oracle/proof conformance slice" \
  python3 "$script_dir/run_conformance_suite.py" \
    --out "$z3_out" \
    --no-default-suite \
    --corpus-dir "$script_dir/conformance-corpus/v1" \
    --logic QF_UF \
    --logic QF_LIA \
    --mode z3-oracle \
    --mode proof-parse \
    --mode proof-replay \
    --timeout 20

run "Validate checked-in Z3 proof corpus manifest" \
  python3 "$script_dir/record_z3_proof_corpus.py" \
    --validate-corpus-manifest

run "Run live Z3 proof rule gate" \
  python3 "$script_dir/record_z3_proof_corpus.py" \
    --out /tmp/holsmt-proof-corpus \
    --expected-rules "$script_dir/proof-corpus/minimal_expected_rules.json" \
    --fail-on-unseen-rules \
    --fail-on-unknown-rules \
    "$script_dir/proof-corpus/minimal_bool_unsat.smt2"

run "Run full Z3 verifier for configured executable" \
  "$script_dir/verify_z3_versions.sh" \
    --versions "$z3_version" \
    --z3 "$z3_version:$z3_path" \
    --out-dir "$out_dir/z3-version-current"

run "Run HOL typecheck driver conformance" \
  python3 "$script_dir/run_conformance_suite.py" \
    --out "$typecheck_out" \
    --no-default-suite \
    --benchmark-dir "$script_dir/tests/conformance/typecheck" \
    --mode typecheck-only

run "Run checked Z3_TAC driver conformance" \
  python3 "$script_dir/run_conformance_suite.py" \
    --out "$z3_tac_out" \
    --no-default-suite \
    --benchmark-dir "$script_dir/tests/conformance/z3_tac" \
    --mode z3-tac

run "Audit coverage manifest against conformance reports" \
  python3 "$script_dir/coverage/audit_coverage_manifest.py" \
    --enforce \
    --conformance-report "$parser_out/conformance.json" \
    --conformance-report "$z3_out/conformance.json" \
    --conformance-report "$typecheck_out/conformance.json" \
    --conformance-report "$z3_tac_out/conformance.json"

run "Run complete SMT-LIB conformance suite" \
  run_complete_conformance_contract \
    "$complete_out/complete-conformance.json" \
    "$script_dir/run_complete_smtlib_conformance.sh" \
      --out-dir "$complete_out" \
      --z3 "$HOL4_Z3_EXECUTABLE"

discover_z3_versions

if [ "${#detected_z3_matrix_versions[@]}" -gt 0 ]; then
  run "Run full Z3 version matrix with local binaries (${detected_z3_matrix_versions[*]})" \
    "$script_dir/verify_z3_versions.sh" \
      "${z3_matrix_args[@]}" \
      --out-dir "$out_dir/z3-version-matrix"
else
  run "Run full Z3 version matrix" \
    "$script_dir/verify_z3_versions.sh" \
      --out-dir "$out_dir/z3-version-matrix"
fi

if "$include_docker"; then
  docker_selftest_args=(
    --rm
    --mount "type=bind,src=$validation_root,dst=/ML/HOL/validation,readonly"
    -e HOLSMT_VALIDATION_DIR=/ML/HOL/validation
    -e HOLSMT_ROOT=/ML/HOL
    -e OUT_DIR=/tmp/holsmt-selftest-shards
  )

  run "Build no-solver Docker image" \
    docker buildx build \
      --load \
      --tag holsmt-nosolver:ci \
      --build-arg SML=poly \
      --build-arg 'BUILDOPTS=--no-cache --expk -j4' \
      -f developers/docker-ci/Dockerfile .

  run "Run no-solver Docker selftest" \
    docker run "${docker_selftest_args[@]}" \
      -e HOL4_Z3_EXECUTABLE= \
      -e HOL4_CVC_EXECUTABLE= \
      -e HOL4_YICES_EXECUTABLE= \
      holsmt-nosolver:ci \
      sh -lc '"$HOLSMT_VALIDATION_DIR/tools/run_selftest.sh" --keep-going'

  for z3_version in 4.12.4 4.13.0; do
    run "Build Docker image for Z3 $z3_version" \
      docker buildx build \
        --load \
        --tag "holsmt-z3:$z3_version" \
        --build-arg SML=poly \
        --build-arg "Z3_VERSION=$z3_version" \
        --build-arg CSDP_VERSION=1 \
        --build-arg 'BUILDOPTS=--no-cache --expk -j4' \
        -f developers/docker-ci/Dockerfile .

    run "Run Docker selftest for Z3 $z3_version" \
      docker run "${docker_selftest_args[@]}" "holsmt-z3:$z3_version" \
        sh -lc '"$HOL4_Z3_EXECUTABLE" -version &&
          "$HOLSMT_VALIDATION_DIR/tools/run_selftest.sh" --keep-going'
  done
fi

if [ "$overall_status" -ne 0 ]; then
  printf '\nHolSmt tests failed. Failed steps:\n' >&2
  printf '  - %s\n' "${failed_steps[@]}" >&2
  printf '\nComplete conformance reports, when produced, are under %s\n' "$complete_out" >&2
  exit "$overall_status"
fi

printf '\nHolSmt tests completed successfully.\n'
