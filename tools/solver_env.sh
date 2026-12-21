# Shared configuration helpers for the native runners.

positive_decimal() {
  local name=$1 value=$2
  if [[ "$value" =~ ^0*([1-9][0-9]*)$ ]] &&
     [ "${BASH_REMATCH[1]}" -ge 1 ] 2>/dev/null; then
    printf '%s\n' "${BASH_REMATCH[1]}"
    return 0
  fi
  printf '%s must be a positive decimal integer\n' "$name" >&2
  return 1
}

anchor_solver_path() {
  local i
  IFS=: read -r -a path_dirs <<< "${PATH:-}:"
  for i in "${!path_dirs[@]}"; do
    if [[ "${path_dirs[i]}" != /* ]]; then
      if [[ "$PWD" == *:* ]]; then
        printf 'Cannot anchor relative PATH entries in directory containing a colon: %s\n' "$PWD" >&2
        return 1
      fi
      path_dirs[i]="$PWD/${path_dirs[i]}"
    fi
  done
  export PATH="$(IFS=:; printf '%s' "${path_dirs[*]}")"
  if [ -n "${TMPDIR:-}" ] && [[ "$TMPDIR" != /* ]]; then
    export TMPDIR="$PWD/$TMPDIR"
  fi
}

use_legacy_solver_settings() {
  if [ "${HOL4_Z3_EXECUTABLE+x}" != x ] && [ -n "${Z3:-}" ]; then
    export HOL4_Z3_EXECUTABLE="$Z3"
  fi
  if [ "${HOL4_CVC_EXECUTABLE+x}" != x ] && [ -n "${CVC5:-}" ]; then
    export HOL4_CVC_EXECUTABLE="$CVC5"
  fi
}

solver_launcher_dir=""

prepare_solver_executable() {
  local variable=$1
  local executable=${!variable-}
  case "$executable" in
    "") return 0 ;;
    /*) ;;
    */*) executable="$PWD/$executable" ;;
    *) executable=$(type -P -- "$executable") || executable="" ;;
  esac
  if [ ! -f "$executable" ] || [ ! -x "$executable" ]; then
    printf 'Configured solver %s is not executable: %s\n' "$variable" "${!variable}" >&2
    return 1
  fi

  # HOL constructs unquoted shell commands, but other consumers need an
  # actual executable filename. Launch the exact file via a safe pathname.
  if [[ "$executable" == *[!a-zA-Z0-9_./+:-]* ]]; then
    if [ -z "$solver_launcher_dir" ]; then
      local new_dir
      new_dir=$(mktemp -d -- "${TMPDIR:-/tmp}/holsmt-solvers.XXXXXXXX") || return 1
      if [[ "$new_dir" == *[!a-zA-Z0-9_./+:-]* ]]; then
        if [[ "$new_dir" == *:* ]]; then
          printf 'Cannot add solver launcher directory to PATH: %s\n' "$new_dir" >&2
          rmdir -- "$new_dir"
          return 1
        fi
        export PATH="$new_dir:$PATH"
      fi
      solver_launcher_dir=$new_dir
      trap 'rm -rf -- "$solver_launcher_dir"' EXIT
    fi
    local launcher="$solver_launcher_dir/${solver_launcher_dir##*/}-$variable"
    printf '#!/usr/bin/env bash\nexec %q "$@"\n' "$executable" > "$launcher" || return 1
    chmod +x "$launcher" || return 1
    executable=$launcher
    if [[ "$launcher" == *[!a-zA-Z0-9_./+:-]* ]]; then
      executable=${launcher##*/}
    fi
  fi
  export "$variable=$executable"
}

z3_version_number() {
  local output=$1
  if [[ "$output" =~ Z3[[:space:]]version[[:space:]]+([0-9]+\.[0-9]+\.[0-9]+)([[:space:]]|$) ]]; then
    printf '%s\n' "${BASH_REMATCH[1]}"
    return 0
  fi
  return 1
}
