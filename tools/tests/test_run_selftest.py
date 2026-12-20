import os
import subprocess
import tempfile
import unittest
from pathlib import Path


RUNNER = Path(__file__).resolve().parents[1] / "run_selftest.sh"


class SelftestRunnerTests(unittest.TestCase):
    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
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
            '  test -x "$solver"\n'
            'done\n'
            'printf "Testing HolSmtLib\\n%s\\nall tests successful\\n" '
            '"$HOL4_SELFTEST_SHARD"',
        )
        for out in (self.root / "out", Path("relative-out")):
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

    def test_bare_solver_names_use_caller_path(self) -> None:
        self.executable("fixture-csdp", 'printf "CSDP configured\\n"')
        self.executable("fixture-yices", 'printf "Yices configured\\n"')
        self.env["PATH"] = "../../bin:" + self.env["PATH"]
        self.env["HOL4_CSDP_EXECUTABLE"] = "fixture-csdp"
        self.env["HOL4_YICES_EXECUTABLE"] = "fixture-yices"
        self.executable(
            "hol",
            '"$HOL4_CSDP_EXECUTABLE"\n'
            '"$HOL4_YICES_EXECUTABLE"\n'
            'printf "Testing HolSmtLib\\nall tests successful\\n"',
        )
        result = self.run_selftest("--no-build")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for shard in range(2):
            output = (self.root / "out" / f"shard-{shard}.stdout").read_text()
            self.assertIn("CSDP configured", output)
            self.assertIn("Yices configured", output)

    def test_bare_z3_cvc_presets_precede_discovery(self) -> None:
        self.env["HOME"] = str(self.root)
        self.env["PATH"] = "../../bin:" + self.env["PATH"]
        (self.holsmt / "z3").mkdir()
        for variable, name, alternate in (
            ("HOL4_Z3_EXECUTABLE", "z3", "z3-4.15-fixture"),
            ("HOL4_CVC_EXECUTABLE", "fixture-cvc5", "cvc5-fixture"),
        ):
            with self.subTest(variable=variable):
                self.executable(name, 'printf "configured solver\\n"')
                self.executable(alternate, "exit 1")
                self.env[variable] = name
                self.executable(
                    "hol",
                    f'"${variable}"\n'
                    'printf "Testing HolSmtLib\\nall tests successful\\n"',
                )
                result = self.run_selftest("--no-build")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                for shard in range(2):
                    output = (self.root / "out" / f"shard-{shard}.stdout").read_text()
                    self.assertIn("configured solver", output)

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


if __name__ == "__main__":
    unittest.main()
