import fcntl
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path


RUNNER = Path(__file__).resolve().parents[1] / "run_selftest.sh"


class SelftestRunnerTests(unittest.TestCase):
    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory(prefix="holsmt runner ")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.holsmt = self.root / "src/HolSmt"
        self.tests = self.holsmt / "tests"
        self.tests.mkdir(parents=True)
        (self.tests / "selftest.sml").touch()
        (self.holsmt / "smtreplayheap").touch()
        (self.holsmt / "smtheap").touch()
        (self.root / "bin").mkdir()
        self.executable("Holmake", 'printf "%s: %s\\n" "${PWD}" "$*"')
        self.env = {
            **os.environ,
            "HOLSMT_ROOT": str(self.root),
            "HOL4_Z3_EXECUTABLE": "",
            "HOL4_CVC_EXECUTABLE": "",
            "HOL4_CSDP_EXECUTABLE": "",
            "HOL4_YICES_EXECUTABLE": "",
            "RUN_SELFTEST_BUILD": "1",
        }

    def executable(self, name: str, body: str) -> None:
        path = self.root / "bin" / name
        path.write_text("#!/bin/sh\nset -eu\n" + body + "\n")
        path.chmod(0o755)

    def run_selftest(
        self, *args: str, cwd: Path | None = None
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [str(RUNNER), "--shards", "2", "--jobs", "1",
             "--timeout", "30", "--out", str(self.root / "out"), *args],
            cwd=self.holsmt if cwd is None else cwd,
            env=self.env, text=True, capture_output=True,
            check=False,
        )

    def test_build_and_run_split_suite(self) -> None:
        launcher_root = self.root / "launcher tmp"
        launcher_root.mkdir()
        self.env["TMPDIR"] = str(launcher_root)
        self.env.pop("OLDPWD", None)
        for variable, name in (
            ("HOL4_Z3_EXECUTABLE", "z3"),
            ("HOL4_CVC_EXECUTABLE", "cvc5"),
            ("HOL4_CSDP_EXECUTABLE", "csdp"),
            ("HOL4_YICES_EXECUTABLE", "yices"),
        ):
            self.executable(name, ":")
            self.env[variable] = f"../../bin/{name}"
        self.executable(
            "hol",
            'test "$PWD" = "$HOLSMT_ROOT/src/HolSmt/tests"\n'
            'test "$*" = "--gcthreads=1 --maxheap 2800 run '
            '--holstate=$HOLSMT_ROOT/src/HolSmt/smtreplayheap selftest"\n'
            'for solver in "$HOL4_Z3_EXECUTABLE" "$HOL4_CVC_EXECUTABLE" '
            '"$HOL4_CSDP_EXECUTABLE" "$HOL4_YICES_EXECUTABLE"; do\n'
            '  executable=$(command -v "$solver")\n'
            '  test -x "$executable"\n'
            '  printf "using %s\\n" "$executable"\n'
            '  $solver\n'
            'done\n'
            'printf "Testing HolSmtLib\\n%s\\nall tests successful\\n" '
            '"$HOL4_SELFTEST_SHARD"',
        )
        for out in (self.root / "out", Path("relative-out"), Path("-")):
            with self.subTest(out=out):
                result = self.run_selftest(
                    "--maxheap", "2800", "--out", str(out)
                )
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(f"{self.holsmt}: smtreplayheap", result.stdout)
                self.assertIn(f"{self.tests}: selftest.exe", result.stdout)
                out_dir = self.holsmt / out
                for shard in range(2):
                    output = (out_dir / f"shard-{shard}.stdout").read_text()
                    self.assertIn(f"\n{shard}/2\n", output)
                    self.assertIn(str(launcher_root), output)
                self.assertEqual(list(launcher_root.iterdir()), [])

    def test_bare_solver_names_use_caller_path(self) -> None:
        self.env["HOME"] = str(self.root)
        solver_bin = self.root / "solver bin"
        solver_bin.symlink_to(self.root / "bin", target_is_directory=True)
        original_path = self.env["PATH"]
        (self.holsmt / "z3").mkdir()
        self.executable("z3-4.15-fixture", "exit 1")
        self.executable("cvc5-fixture", "exit 1")
        for variable, name in (
            ("HOL4_Z3_EXECUTABLE", "z3"),
            ("HOL4_CVC_EXECUTABLE", "fixture-cvc5"),
            ("HOL4_CSDP_EXECUTABLE", "fixture-csdp"),
            ("HOL4_YICES_EXECUTABLE", "fixture-yices"),
        ):
            self.executable(name, 'printf "configured solver\\n"')
            self.env[variable] = name
            # Native solvers are invoked through unquoted shell commands.
            self.executable(
                "hol",
                f'cd "$HOLSMT_ROOT"\n${variable}\n'
                'printf "Testing HolSmtLib\\nall tests successful\\n"',
            )
            for directory in ("../../solver bin", str(solver_bin)):
                with self.subTest(variable=variable, directory=directory):
                    self.env["PATH"] = f"{directory}:{original_path}"
                    result = self.run_selftest("--no-build")
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    for shard in range(2):
                        output = (self.root / "out" / f"shard-{shard}.stdout").read_text()
                        self.assertIn("configured solver", output)

    def test_bare_solver_name_selects_executable_before_builtin(self) -> None:
        self.executable("test", 'printf "configured solver\\n"')
        self.env["PATH"] = f"{self.root / 'bin'}:{self.env['PATH']}"
        self.env["HOL4_Z3_EXECUTABLE"] = "test"
        self.executable(
            "hol",
            '$HOL4_Z3_EXECUTABLE\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        result = self.run_selftest("--no-build")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("configured solver", (self.root / "out/shard-0.stdout").read_text())

    def test_relative_path_in_colon_directory_is_rejected(self) -> None:
        caller = self.root / "caller:dir"
        caller.mkdir()
        (caller / "bin").symlink_to(self.root / "bin", target_is_directory=True)
        self.env["PATH"] = f"bin:{self.env['PATH']}"
        self.executable("hol", 'touch "$HOLSMT_ROOT/actually-ran"')
        result = self.run_selftest("--no-build", cwd=caller)
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertFalse((self.root / "actually-ran").exists())

    def test_legacy_solver_settings_precede_auto_discovery(self) -> None:
        self.env["HOME"] = str(self.root)
        self.env["PATH"] = f"../../bin:{self.env['PATH']}"
        for primary, legacy, name, other in (
            ("HOL4_Z3_EXECUTABLE", "Z3", "legacy-z3", "z3-4.15-fixture"),
            ("HOL4_CVC_EXECUTABLE", "CVC5", "legacy-cvc5", "cvc5-fixture"),
        ):
            self.env.pop(primary)
            self.env[legacy] = f"../../bin/{name}"
            self.executable(name, 'printf "legacy solver\\n"')
            self.executable(other, "exit 1")
        self.executable(
            "hol",
            '$HOL4_Z3_EXECUTABLE\n$HOL4_CVC_EXECUTABLE\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        result = self.run_selftest("--no-build")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.root / "out/shard-0.stdout").read_text().count("legacy solver"), 2)

    def test_missing_configured_solver_is_not_replaced(self) -> None:
        self.env["HOME"] = str(self.root)
        self.env["PATH"] = f"{self.root / 'bin'}:{self.env['PATH']}"
        self.executable("z3-4.15-fixture", ":")
        self.executable("cvc5-fixture", ":")
        self.executable(
            "hol",
            'touch "$HOLSMT_ROOT/actually-ran"\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        original_env = self.env.copy()
        for primary, legacy in (
            ("HOL4_Z3_EXECUTABLE", "Z3"), ("HOL4_CVC_EXECUTABLE", "CVC5")
        ):
            for setting in (primary, legacy):
                with self.subTest(setting=setting):
                    self.env = original_env.copy()
                    self.env.pop(primary)
                    self.env[setting] = "missing-configured-solver"
                    result = self.run_selftest("--no-build")
                    self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                    self.assertFalse((self.root / "actually-ran").exists())

    def test_unavailable_optional_solver_fails_at_setup(self) -> None:
        non_executable = self.root / "non-executable"
        non_executable.touch()
        self.executable(
            "hol",
            'touch "$HOLSMT_ROOT/actually-ran"\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        original_env = self.env.copy()
        for variable in ("HOL4_CSDP_EXECUTABLE", "HOL4_YICES_EXECUTABLE"):
            for executable in ("missing-configured-solver", str(non_executable)):
                with self.subTest(variable=variable, executable=executable):
                    self.env = original_env.copy()
                    self.env[variable] = executable
                    result = self.run_selftest("--no-build")
                    self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                    self.assertFalse((self.root / "actually-ran").exists())

    def test_discovery_uses_path_without_home(self) -> None:
        self.env.pop("HOME", None)
        self.env["PATH"] = f"{self.root / 'bin'}:{self.env['PATH']}"
        for setting in ("HOL4_Z3_EXECUTABLE", "HOL4_CVC_EXECUTABLE", "Z3", "CVC5"):
            self.env.pop(setting, None)
        self.executable("z3-4.15-fixture", 'printf "discovered z3\\n"')
        self.executable("cvc5-fixture", 'printf "discovered cvc5\\n"')
        self.executable(
            "hol",
            '$HOL4_Z3_EXECUTABLE\n$HOL4_CVC_EXECUTABLE\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        result = self.run_selftest("--no-build")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        output = (self.root / "out/shard-0.stdout").read_text()
        self.assertIn("discovered z3", output)
        self.assertIn("discovered cvc5", output)

    def test_resource_bounds_are_decimal(self) -> None:
        self.executable(
            "hol", 'printf "Testing HolSmtLib\\n%s\\nall tests successful\\n" '
            '"$HOL4_SELFTEST_SHARD"',
        )
        result = self.run_selftest(
            "--no-build", "--shards", "08", "--maxheap", "02800",
            "--jobs", "01", "--rss-limit-mb", "09500", "--timeout", "030",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("8 shards, 1 concurrent, --maxheap 2800 MB, RSS budget 9500 MB, timeout 30s", result.stdout)
        for shard in range(8):
            self.assertIn(f"\n{shard}/8\n", (self.root / f"out/shard-{shard}.stdout").read_text())

    def test_invalid_resource_bounds_fail_before_shards(self) -> None:
        self.executable(
            "hol",
            'touch "$HOLSMT_ROOT/actually-ran"\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        for flag, value in (("--maxheap", "0"), ("--maxheap", "4G"),
                            ("--jobs", "invalid"), ("--rss-limit-mb", "invalid"),
                            ("--timeout", "30sec"), ("--timeout", "0")):
            with self.subTest(flag=flag, value=value):
                result = self.run_selftest("--no-build", flag, value)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn("positive decimal integer", result.stderr)
                self.assertFalse((self.root / "actually-ran").exists())

        self.env["SHARD_TIMEOUT"] = "30sec"
        result = subprocess.run(
            [str(RUNNER), "--no-build", "--shards", "1", "--jobs", "1",
             "--out", str(self.root / "out")],
            cwd=self.root, env=self.env, text=True, capture_output=True, check=False,
        )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("timeout must be a positive decimal integer", result.stderr)
        self.assertFalse((self.root / "actually-ran").exists())

    def test_full_gate_keeps_bare_z3_callable(self) -> None:
        tools = self.root / "validation/tools"
        tools.mkdir(parents=True)
        for name in ("run_holsmt_tests.sh", "run_selftest.sh", "solver_env.sh"):
            shutil.copy2(RUNNER.parent / name, tools / name)
        verifier = tools / "verify_z3_versions.sh"
        verifier.write_text(
            '#!/bin/sh\nset -eu\nfound=false\nwhile [ "$#" -gt 0 ]; do\n'
            '  case "$1" in\n'
            '    4.15.3:*) test -x "${1#*:}"; "${1#*:}" -version >/dev/null; found=true;;\n'
            '    --out-dir) shift; case "$1" in "$EXPECTED_GATE_OUT"/*) ;; *) exit 1;; esac;;\n'
            '  esac\n  shift\n'
            'done\n"$found"\n'
        )
        verifier.chmod(0o755)
        complete = tools / "run_complete_smtlib_conformance.sh"
        complete.write_text(
            '#!/bin/sh\nset -eu\n'
            '"$HOL4_CVC5_EXECUTABLE" --version\n'
            'test -x "$HOLSMT_Z3_4_11_2"\n'
            '"$HOLSMT_Z3_4_11_2" -version\n'
        )
        complete.chmod(0o755)
        coverage = tools / "coverage"
        coverage.mkdir()
        for name in ("smtlib_coverage.json", "SMTLIB_COVERAGE.md"):
            (coverage / name).touch()
        sos = self.root / "src/real/selftest_sos.exe"
        sos.parent.mkdir()
        sos.write_text("#!/bin/sh\nexit 0\n")
        sos.chmod(0o755)
        self.executable("python3", 'if [ "$1" = - ]; then exit 1; fi')
        self.executable("z3-probe", 'printf "Z3 version 4.15.3 - configured\\n"')
        self.executable("z3-4.15.0-broken", 'printf "Z3 version 4.15.3\\n"; exit 1')
        self.executable("z3", 'printf "Z3 version 4.15.3 - default\\n"')
        self.executable("cvc5-probe", 'printf "cvc5 version 1.3.4\\n"')
        self.executable("versioned-z3", 'printf "Z3 version 4.11.2\\n"')
        (self.root / "bin/z3-4.15.3").symlink_to("z3-probe")
        (self.root / "bin/loop").symlink_to(".", target_is_directory=True)
        self.executable(
            "hol",
            '$HOL4_Z3_EXECUTABLE -version\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        caller = self.root / "caller"
        caller.mkdir()
        solver_bin = caller / "solver bin"
        solver_bin.symlink_to(self.root / "bin", target_is_directory=True)
        self.env.update({
            "HOLSMT_ROOT": "..",
            "PATH": "solver bin:/usr/bin:/bin",
            "SHARDS": "2", "JOBS": "1", "OUT_DIR": "out",
            "EXPECTED_GATE_OUT": str(caller / "gate reports"),
            "HOL4_CVC5_EXECUTABLE": "./solver bin/cvc5-probe",
            "HOLSMT_Z3_4_11_2": "./solver bin/versioned-z3",
            "LC_ALL": "C",
        })
        self.env.pop("HOME", None)
        self.env["HOL4_Z3_EXECUTABLE"] = "z3-4.15.0-broken"
        result = subprocess.run(
            [str(tools / "run_holsmt_tests.sh"), "--no-clean", "--out-dir", "gate reports"],
            cwd=caller, env=self.env, text=True, capture_output=True, check=False,
        )
        with self.subTest(preset="broken probe"):
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("Z3 version probe failed", result.stderr)
            self.assertNotIn("==>", result.stdout)
        for preset in ("z3-probe", "./solver bin/z3-probe", "", None):
            with self.subTest(preset=preset):
                self.env["Z3"] = "./solver bin/z3-probe"
                if preset is None:
                    self.env.pop("HOL4_Z3_EXECUTABLE", None)
                    self.env["HOL4_CVC5_EXECUTABLE"] = "cvc5-probe"
                    self.env["HOLSMT_Z3_4_11_2"] = "versioned-z3"
                else:
                    self.env["HOL4_Z3_EXECUTABLE"] = preset
                result = subprocess.run(
                    [str(tools / "run_holsmt_tests.sh"), "--no-clean",
                     "--out-dir", "gate reports"],
                    cwd=caller, env=self.env, text=True, capture_output=True,
                    check=False,
                )
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertNotIn("File system loop", result.stderr)
                self.assertIn("ALL SHARDS PASSED (2 shards)", result.stdout)
                for shard in range(2):
                    output = (caller / "out" / f"shard-{shard}.stdout").read_text()
                    expected = "default" if preset == "" else "configured"
                    self.assertIn(f"Z3 version 4.15.3 - {expected}", output)

    def test_version_verifier_uses_cached_z3_in_space_directory(self) -> None:
        caller = self.root / "caller"
        caller.mkdir()
        physical = caller / "physical"
        (physical / "target").mkdir(parents=True)
        (caller / "link").symlink_to(physical / "target", target_is_directory=True)
        logical = caller / "matrix reports/results/4.15.3"
        logical.mkdir(parents=True)
        stale_smoke = logical / "nonlinear-replay.sml"
        stale_smoke.write_text("stale smoke script\n")
        cached = caller / "cache dir/z3-4.15.3/release/bin/z3"
        installed = self.root / "installed release"
        (installed / "release/bin").mkdir(parents=True)
        cache_version = caller / "cache dir/z3-4.15.3"
        cache_version.parent.mkdir()
        cache_version.symlink_to(installed, target_is_directory=True)
        self.executable("z3-release", 'printf "Z3 version 4.15.3\\n"')
        cached.symlink_to(self.root / "bin/z3-release")
        self.executable("z3-stale", 'printf "Z3 version 4.14.1\\n"')
        stale_candidate = installed / "old/bin/z3"
        stale_candidate.parent.mkdir(parents=True)
        stale_candidate.symlink_to(self.root / "bin/z3-stale")
        stale_result = physical / "matrix reports/results/4.12.4/result.json"
        stale_result.parent.mkdir(parents=True)
        stale_result.write_text('{"version":"4.12.4","status":"fail"}\n')
        self.executable("curl", "exit 1")
        self.executable("python3", ":")
        self.executable(
            "hol",
            'if [ "$#" -eq 0 ]; then grep -q "val th = prove("; else\n'
            '  printf "Testing HolSmtLib\\nall tests successful\\n"\nfi',
        )
        self.env["PATH"] = f"{self.root / 'bin'}:{self.env['PATH']}"
        self.env["LC_ALL"] = "C"
        for from_cache in (True, False):
            with self.subTest(from_cache=from_cache):
                if not from_cache:
                    cached.unlink()
                    self.env["FIXTURE_RELEASE"] = str(self.root / "bin/z3-release")
                    self.env["FIXTURE_CACHE"] = str(cached)
                    self.env["FIXTURE_DOWNLOAD_LOCK"] = str(
                        cache_version / ".holsmt-z3-download.lock"
                    )
                    self.executable("uname", 'printf "x86_64\\n"')
                    lock_probe = 'if flock -n "$FIXTURE_DOWNLOAD_LOCK" -c true; then exit 1; fi'
                    self.executable("curl", lock_probe)
                    self.executable(
                        "unzip", lock_probe + '\nln -s "$FIXTURE_RELEASE" "$FIXTURE_CACHE"'
                    )
                result = subprocess.run(
                    [str(RUNNER.parent / "verify_z3_versions.sh"), "--versions", "4.15.3",
                     "--shards", "1", "--jobs", "1", "--download-dir", "cache dir",
                     "--out-dir", "link/../matrix reports"],
                    cwd=caller, env=self.env, text=True, capture_output=True, check=False,
                )
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                report = json.loads((physical / "matrix reports/report.json").read_text())
                self.assertEqual(len(report["versions"]), 1)
                self.assertEqual(report["versions"][0]["z3_path"], str(cached))
                self.assertEqual(report["versions"][0]["status"], "pass")
                self.assertEqual(stale_smoke.read_text(), "stale smoke script\n")

    def test_version_verifier_rejects_locked_output(self) -> None:
        out = self.root / "matrix reports"
        out.mkdir()
        report = out / "report.json"
        report.write_text("active run\n")
        self.executable("z3-lock-fixture", 'printf "Z3 version 4.15.3\\n"')
        self.executable("python3", ":")
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        self.env["PATH"] = f"{self.root / 'bin'}:{self.env['PATH']}"
        fd = os.open(out / ".holsmt-z3-matrix.lock", os.O_WRONLY | os.O_CREAT, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            result = subprocess.run(
                [str(RUNNER.parent / "verify_z3_versions.sh"), "--versions", "4.15.3",
                 "--z3", f"4.15.3:{self.root / 'bin/z3-lock-fixture'}",
                 "--shards", "1", "--jobs", "1", "--out-dir", str(out)],
                cwd=self.root, env=self.env, text=True, capture_output=True, check=False,
            )
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertEqual(report.read_text(), "active run\n")
            self.assertFalse((out / "results").exists())
        finally:
            os.close(fd)

    def run_local_version_verifier(
        self, *args: str, z3_path: str | None = None,
        verifier: Path = RUNNER.parent / "verify_z3_versions.sh",
    ) -> subprocess.CompletedProcess[str]:
        self.executable("z3-verifier", 'printf "Z3 version 4.15.3\\n"')
        if z3_path is None:
            z3_path = str(self.root / "bin/z3-verifier")
        self.executable("python3", ":")
        self.env["PATH"] = f"{self.root / 'bin'}:{self.env['PATH']}"
        return subprocess.run(
            [str(verifier), "--versions", "4.15.3",
             "--z3", f"4.15.3:{z3_path}",
             "--shards", "1", "--jobs", "1", "--out-dir", str(self.root / "matrix"),
             *args], cwd=self.root, env=self.env, text=True, capture_output=True,
            check=False,
        )

    def test_version_verifier_setup_error_ignores_old_reports(self) -> None:
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        result_dir = self.root / "matrix/results/4.15.3"
        shards = result_dir / "shards"
        shards.mkdir(parents=True)
        stale = shards / "shard-0.stdout"
        stale.write_text("CSDP not found: foreign report\n")
        fd = os.open(shards / ".holsmt-selftest.lock", os.O_WRONLY | os.O_CREAT, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            result = self.run_local_version_verifier()
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            report = json.loads((result_dir / "result.json").read_text())
            self.assertEqual(report["status"], "error")
            self.assertNotIn("foreign report", report["detail"])
            self.assertEqual(stale.read_text(), "CSDP not found: foreign report\n")
        finally:
            os.close(fd)
        for maxheap in ("0", "4G"):
            with self.subTest(maxheap=maxheap):
                self.env["MAXHEAP"] = maxheap
                result = self.run_local_version_verifier()
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                report = json.loads((result_dir / "result.json").read_text())
                self.assertEqual(report["status"], "error")
                self.assertNotIn("foreign report", report["detail"])
                self.assertIn("maxheap must be a positive decimal integer", report["detail"])
                self.assertEqual(stale.read_text(), "CSDP not found: foreign report\n")
        self.env.pop("MAXHEAP", None)
        for message, status in (("CSDP not found", "blocked"),
                                ("CSDP executable not found", "blocked"),
                                ("failed on term", "fail")):
            with self.subTest(message=message):
                self.env["FIXTURE_SHARD_ERROR"] = message
                self.executable(
                    "hol",
                    'if [ "$#" -eq 0 ]; then exit 0; fi\n'
                    'printf "%s\\n" "$FIXTURE_SHARD_ERROR"; exit 1',
                )
                result = self.run_local_version_verifier()
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                report = json.loads((result_dir / "result.json").read_text())
                self.assertEqual(report["status"], status)
                self.assertIn(message, report["detail"])

    def test_version_verifier_rejects_non_file_override(self) -> None:
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        for name in ("", str(self.root), "bin"):
            with self.subTest(path=name):
                result = self.run_local_version_verifier(z3_path=name)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                report = json.loads((self.root / "matrix/results/4.15.3/result.json").read_text())
                self.assertEqual(report["status"], "error")
                self.assertEqual(report["failed_phase"], "setup")

    def test_z3_version_verifier_ignores_unused_cvc5_settings(self) -> None:
        self.executable(
            "hol",
            'test "${HOL4_CVC_EXECUTABLE+x}" = x\n'
            'test -z "$HOL4_CVC_EXECUTABLE"\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        for variable in ("HOL4_CVC_EXECUTABLE", "CVC5"):
            with self.subTest(variable=variable):
                self.env.pop("HOL4_CVC_EXECUTABLE", None)
                self.env.pop("CVC5", None)
                self.env[variable] = str(self.root / "missing-cvc5")
                result = self.run_local_version_verifier()
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                report = json.loads((self.root / "matrix/results/4.15.3/result.json").read_text())
                self.assertEqual(report["status"], "pass")

    def test_version_verifier_rejects_invalid_version_mapping(self) -> None:
        self.executable("Holmake", 'touch "$HOLSMT_ROOT/actually-built"')
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        for mapping, message in (
            ("4.15.3", "invalid --z3 mapping"),
            ("4.15.3/:bin/z3-verifier", "invalid --z3 mapping"),
            ("4.15.3:bin/z3-other", "duplicate --z3 mapping"),
            ("4.14.1:bin/z3-other", "--z3 mapping is not requested"),
        ):
            with self.subTest(mapping=mapping):
                result = self.run_local_version_verifier("--z3", mapping)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(message, result.stderr)
                self.assertFalse((self.root / "actually-built").exists())
                self.assertFalse((self.root / "matrix/report.json").exists())

    def test_version_verifier_launcher_failure_keeps_other_version_results(self) -> None:
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        self.executable("z3-4.14.1", 'printf "Z3 version 4.14.1\\n"')
        self.executable("z3-4.13.0", 'printf "Z3 version 4.13.0\\n"')
        unavailable_tmp = self.root / "not-a-directory"
        unavailable_tmp.touch()
        unrepresentable_tmp = self.root / "colon: path"
        unrepresentable_tmp.mkdir()
        report_path = self.root / "matrix/report.json"
        report_path.parent.mkdir()
        with tempfile.TemporaryDirectory(prefix="holsmt-z3-") as solver_dir:
            plain_z3 = Path(solver_dir) / "z3"
            plain_z3.symlink_to(self.root / "bin/z3-4.14.1")
            for tmpdir in (unavailable_tmp, unrepresentable_tmp):
                with self.subTest(tmpdir=tmpdir):
                    self.env["TMPDIR"] = str(tmpdir)
                    report_path.write_text("stale report\n")
                    result = self.run_local_version_verifier(
                        "--versions", "4.15.3,4.14.1,4.13.0",
                        "--z3", f"4.14.1:{plain_z3}",
                        "--z3", "4.13.0:bin/z3-4.13.0",
                    )
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    rows = json.loads(report_path.read_text())["versions"]
                    self.assertEqual([row["version"] for row in rows],
                                     ["4.15.3", "4.14.1", "4.13.0"])
                    self.assertEqual(rows[1]["status"], "pass")
                    for failed in (rows[0], rows[2]):
                        self.assertEqual(failed["status"], "error")
                        self.assertEqual(failed["failed_phase"], "nonlinear-replay-setup")
                        self.assertIn("cannot prepare Z3 executable", failed["detail"])
        self.assertEqual(list(unrepresentable_tmp.iterdir()), [])

    def test_version_verifier_uses_own_shard_diagnostics(self) -> None:
        tools = self.root / "validation/tools"
        tools.mkdir(parents=True)
        verifier = tools / "verify_z3_versions.sh"
        shutil.copy2(RUNNER.parent / verifier.name, verifier)
        shutil.copy2(RUNNER.parent / "solver_env.sh", tools)
        wrapper = tools / RUNNER.name
        wrapper.write_text(
            '#!/bin/bash\n'
            'rc=0\n"$FIXTURE_RUNNER" "$@" || rc=$?\n'
            'FIXTURE_SHARD_ERROR="failed on term: foreign report" '
            '"$FIXTURE_RUNNER" "$@" >/dev/null || true\nexit "$rc"\n'
        )
        wrapper.chmod(0o755)
        self.env["FIXTURE_RUNNER"] = str(RUNNER)
        self.env["FIXTURE_SHARD_ERROR"] = "CSDP not found: own report"
        self.executable(
            "hol",
            'if [ "$#" -eq 0 ]; then exit 0; fi\n'
            'printf "%s\\n" "$FIXTURE_SHARD_ERROR"\n'
            'i=0; while [ "$i" -lt 20 ]; do echo filler; i=$((i+1)); done\nexit 1',
        )
        result = self.run_local_version_verifier(verifier=verifier)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        result_dir = self.root / "matrix/results/4.15.3"
        self.assertIn("foreign report", (result_dir / "shards/shard-0.stdout").read_text())
        report = json.loads((result_dir / "result.json").read_text())
        self.assertEqual(report["status"], "blocked")
        log = (result_dir / "selftest.stdout").read_text()
        self.assertIn("CSDP not found: own report", log)
        self.assertNotIn("foreign report", log)

    @unittest.skipIf(os.geteuid() == 0, "requires non-root file permissions")
    def test_version_verifier_unwritable_stdout_is_setup_error(self) -> None:
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        for phase in ("nonlinear-replay", "selftest"):
            with self.subTest(phase=phase):
                out = self.root / f"matrix-{phase}"
                result_dir = out / "results/4.15.3"
                result_dir.mkdir(parents=True)
                stdout = result_dir / f"{phase}.stdout"
                contents = "CSDP not found: stale report\nSELFTEST FAILED\n"
                stdout.write_text(contents)
                (result_dir / f"{phase}.stderr").write_text("")
                stdout.chmod(0o444)
                result = self.run_local_version_verifier("--out-dir", str(out))
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                report = json.loads((result_dir / "result.json").read_text())
                self.assertEqual(report["status"], "error")
                self.assertEqual(report["failed_phase"], f"{phase}-setup")
                self.assertNotIn("stale report", report["detail"])
                self.assertEqual(stdout.read_text(), contents)

    def test_version_verifier_rejects_invalid_resource_bounds_before_build(self) -> None:
        self.executable("Holmake", 'touch "$HOLSMT_ROOT/actually-built"')
        self.executable("hol", 'touch "$HOLSMT_ROOT/actually-ran"')
        for flag, value in (("--timeout", "30sec"), ("--timeout", "0"),
                            ("--shards", "0"), ("--shards", "invalid"),
                            ("--jobs", "0"), ("--jobs", "invalid")):
            with self.subTest(flag=flag, value=value):
                result = self.run_local_version_verifier(flag, value)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"{flag[2:]} must be a positive decimal integer", result.stderr)
                self.assertFalse((self.root / "actually-built").exists())
                self.assertFalse((self.root / "actually-ran").exists())
                self.assertFalse((self.root / "matrix/report.json").exists())

    def test_version_verifier_nonlinear_failure_classification(self) -> None:
        for message, status in (("CSDP not found", "blocked"),
                                ("CSDP executable not found", "blocked"),
                                ("replay failed", "fail")):
            with self.subTest(message=message):
                self.env["FIXTURE_REPLAY_ERROR"] = message
                self.executable(
                    "hol",
                    'printf "%s\\n" "$FIXTURE_REPLAY_ERROR"; exit 1',
                )
                result = self.run_local_version_verifier()
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                report = json.loads((self.root / "matrix/results/4.15.3/result.json").read_text())
                self.assertEqual(report["status"], status)
                self.assertIn(message, report["detail"])

    def test_version_verifier_rejects_mismatched_local_version(self) -> None:
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        self.executable("z3-wrong-version", 'printf "Z3 version 4.14.1\\n"')
        result = self.run_local_version_verifier(
            z3_path=str(self.root / "bin/z3-wrong-version")
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        result_dir = self.root / "matrix/results/4.15.3"
        report = json.loads((result_dir / "result.json").read_text())
        self.assertEqual(report["status"], "error")
        self.assertEqual(report["failed_phase"], "setup")
        self.assertIn("4.14.1", report["z3_version_output"])
        self.assertFalse((result_dir / "minimal-proof.stdout").exists())

    def test_version_verifier_parses_multiline_versions(self) -> None:
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        self.executable("z3-4.14.1", 'printf "Z3 version 4.14.1\\n"')
        result = self.run_local_version_verifier(
            "--versions", "4.15.3,\n4.14.1",
            "--z3", f"4.14.1:{self.root / 'bin/z3-4.14.1'}",
            "--shards", "01", "--jobs", "auto",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads((self.root / "matrix/report.json").read_text())
        self.assertEqual([row["version"] for row in report["versions"]], ["4.15.3", "4.14.1"])

    def test_version_verifier_rejects_duplicate_versions(self) -> None:
        marker = self.root / "first-shard-failed"
        self.env["FIXTURE_FIRST_SHARD"] = str(marker)
        self.executable(
            "hol",
            'if [ "$#" -eq 0 ]; then exit 0; fi\n'
            'if [ ! -f "$FIXTURE_FIRST_SHARD" ]; then touch "$FIXTURE_FIRST_SHARD"; exit 1; fi\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        result = self.run_local_version_verifier("--versions", "4.15.3,4.15.3")
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("duplicate Z3 version", result.stderr)
        self.assertFalse(marker.exists())
        self.assertFalse((self.root / "matrix/results").exists())

    def test_version_verifier_rejects_path_alias_release(self) -> None:
        self.executable("hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"')
        result = self.run_local_version_verifier(
            "--versions", "4.15.3/ 4.15.3",
            "--z3", f"4.15.3/:{self.root / 'bin/z3-verifier'}",
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("invalid Z3 version", result.stderr)
        self.assertFalse((self.root / "matrix/results").exists())

    def test_help_with_cdpath_set(self) -> None:
        self.env["CDPATH"] = "."
        for name in ("run_selftest.sh", "run_holsmt_tests.sh", "verify_z3_versions.sh"):
            with self.subTest(script=name):
                result = subprocess.run(
                    [f"tools/{name}", "--help"], cwd=RUNNER.parent.parent,
                    env=self.env, text=True, capture_output=True, check=False,
                )
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_script_directory_uses_physical_parent(self) -> None:
        physical = self.root / "physical"
        (physical / "target").mkdir(parents=True)
        (self.root / "link").symlink_to(physical / "target", target_is_directory=True)
        tools = physical / "validation/tools"
        tools.mkdir(parents=True)
        logical = self.root / "validation/tools"
        logical.mkdir(parents=True)
        (logical / "solver_env.sh").write_text("exit 77\n")
        shutil.copy2(RUNNER.parent / "solver_env.sh", tools)
        for name in ("run_selftest.sh", "run_holsmt_tests.sh", "verify_z3_versions.sh"):
            shutil.copy2(RUNNER.parent / name, tools)
            script_link = self.root / name
            script_link.symlink_to(tools / name)
            for script in (self.root / "link/../validation/tools" / name, script_link):
                with self.subTest(script=script):
                    result = subprocess.run(
                        [str(script), "--help"], cwd=self.root, env=self.env,
                        text=True, capture_output=True, check=False,
                    )
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_output_uses_physical_parent(self) -> None:
        alias = self.root / "alias" / "HolSmt"
        alias.parent.mkdir()
        alias.symlink_to(self.holsmt, target_is_directory=True)
        self.env["PWD"] = str(alias)
        logical_out = alias.parent / "reports"
        logical_out.mkdir()
        previous_log = logical_out / "shard-0.stdout"
        previous_log.write_text("previous run")
        self.executable(
            "hol", 'printf "Testing HolSmtLib\\nall tests successful\\n"'
        )

        result = self.run_selftest("--no-build", "--out", "../reports", cwd=alias)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        physical_out = self.holsmt.parent / "reports"
        for shard in range(2):
            self.assertEqual(
                (physical_out / f"shard-{shard}.status").read_text().strip(), "0"
            )
        self.assertEqual(previous_log.read_text(), "previous run")

    def test_other_suite_cannot_pass(self) -> None:
        self.executable(
            "hol", 'printf "Testing a different suite\\nall tests successful\\n"'
        )
        result = self.run_selftest("--no-build")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_cannot_clear_previous_reports(self) -> None:
        (self.root / "out/shard-0.stdout").mkdir(parents=True)
        self.executable(
            "hol",
            'touch "$HOLSMT_ROOT/actually-ran"\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        result = self.run_selftest("--no-build")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertFalse((self.root / "actually-ran").exists())

    def test_locked_output_preserves_active_reports(self) -> None:
        out = self.root / "out"
        out.mkdir()
        report = out / "shard-0.stdout"
        report.write_text("active run\n")
        self.executable(
            "hol",
            'touch "$HOLSMT_ROOT/actually-ran"\n'
            'if flock -n "$HOLSMT_ROOT/out/.holsmt-selftest.lock" true; then exit 1; fi\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        fd = os.open(out / ".holsmt-selftest.lock", os.O_WRONLY | os.O_CREAT, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            result = self.run_selftest("--no-build")
            self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
            self.assertFalse((self.root / "actually-ran").exists())
            self.assertEqual(report.read_text(), "active run\n")
        finally:
            os.close(fd)
        result = self.run_selftest("--no-build")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    @unittest.skipIf(os.geteuid() == 0, "requires non-root file permissions")
    def test_unwritable_output_cannot_start_shards(self) -> None:
        out = self.root / "out"
        out.mkdir()
        (out / ".holsmt-selftest.lock").touch()
        self.executable(
            "hol",
            'touch "$HOLSMT_ROOT/actually-ran"\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        out.chmod(0o555)
        try:
            result = self.run_selftest("--no-build")
            self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
            self.assertFalse((self.root / "actually-ran").exists())
        finally:
            out.chmod(0o755)

    def test_unreadable_output_cannot_reuse_passing_reports(self) -> None:
        out = self.root / "out"
        out.mkdir()
        (out / "shard-0.status").write_text("0\n")
        (out / "shard-0.stdout").write_text(
            "Testing HolSmtLib\nall tests successful\n"
        )
        for report in out.iterdir():
            report.chmod(0o444)
        self.executable(
            "hol",
            'touch "$HOLSMT_ROOT/actually-ran"\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        out.chmod(0o111)
        try:
            result = self.run_selftest("--no-build", "--shards", "1")
            if os.access(out, os.R_OK | os.W_OK):
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertTrue((self.root / "actually-ran").exists())
            else:
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertFalse((self.root / "actually-ran").exists())
        finally:
            out.chmod(0o755)


if __name__ == "__main__":
    unittest.main()
