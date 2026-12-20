# Preserve solver selection across directory changes in the native runners.

anchor_solver_path() {
  local i
  IFS=: read -r -a path_dirs <<< "${PATH:-}:"
  for i in "${!path_dirs[@]}"; do
    [[ "${path_dirs[i]}" = /* ]] || path_dirs[i]="$PWD/${path_dirs[i]}"
  done
  export PATH="$(IFS=:; printf '%s' "${path_dirs[*]}")"
}

solver_launcher_dir=""

prepare_solver_executable() {
  local variable=$1
  local executable=${!variable-}
  case "$executable" in
    "") return 0 ;;
    /*) ;;
    */*) executable="$PWD/$executable" ;;
  esac

  # HOL constructs unquoted shell commands, but other consumers need an
  # actual executable filename. Launch the exact file via a safe pathname.
  if [[ "$executable" == *[!a-zA-Z0-9_./+-]* ]]; then
    if [[ "$executable" != */* ]]; then
      executable=$(type -P -- "$executable") || return 0
    fi
    if [ -f "$executable" ] && [ -x "$executable" ]; then
      if [ -z "$solver_launcher_dir" ]; then
        solver_launcher_dir=$(mktemp -d /tmp/holsmt-solvers.XXXXXXXX) || return 1
        trap 'rm -rf -- "$solver_launcher_dir"' EXIT
      fi
      local launcher="$solver_launcher_dir/$variable"
      printf '#!/usr/bin/env bash\nexec %q "$@"\n' "$executable" > "$launcher" || return 1
      chmod +x "$launcher" || return 1
      executable=$launcher
    fi
  fi
  export "$variable=$executable"
}
