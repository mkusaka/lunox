"""Regression tests for the non-soft Lua suite runner."""
import subprocess
import unittest
from unittest.mock import patch
from types import SimpleNamespace

import full_suite as runner
import native_cases


class FullSuite(unittest.TestCase):
    def summarize(self, stdout, code=0, stderr=b""):
        process = subprocess.CompletedProcess([], code, stdout, stderr)
        return runner.summarize(process, "all")

    def transcript(self):
        direct = {v: k for k, v in runner.DIRECT.items()}
        rows = [direct.get(n, f"***** FILE '{n}.lua'*****".encode()) for n in runner.ORDER]
        return b"\n".join(rows + [runner.FINISH])

    def test_required_markers_and_no_silent_skip(self):
        data = self.transcript()
        self.assertTrue(self.summarize(data).passed)
        for damaged in (data.replace(b"utf8.lua", b"other.lua"), data[:-1],
                        data.replace(b"testing scanner", b""), data + b"\nskipping file tests"):
            self.assertFalse(self.summarize(damaged).passed)
        self.assertFalse(self.summarize(data, code=1).passed)

    def test_internal_and_portability_skips(self):
        result = self.summarize(b"testC not active\n" + self.transcript())
        rows = runner.coverage(result)
        self.assertEqual(rows["main"], "skip (shell)")
        for name in runner.INTERNAL:
            self.assertEqual(rows[name], "skip (T)")
        self.assertEqual(rows["files"], "returned")
        self.assertFalse(self.summarize(runner.CAPABILITY).passed)

    def test_incomplete_run_and_private_diagnostic(self):
        partial = self.transcript().split(b"***** FILE 'calls.lua'")[0]
        result = self.summarize(partial, 1, b"private-dir/input/db.lua:123: details")
        self.assertEqual(result.status, "exit 1 at db.lua:123")
        rows = runner.coverage(result)
        self.assertEqual(rows["db"], "incomplete")
        self.assertEqual(rows["calls"], "unconfirmed")

    def test_aggregate_counts_blocked_capabilities(self):
        blocked = runner.blocked_cases()
        self.assertEqual({name.split()[0] for name in blocked}, {"files.lua", "main.lua"})
        self.assertEqual(runner.exit_status([True, True]), 0)
        self.assertEqual(runner.exit_status([]), 1)
        self.assertEqual(runner.exit_status([True, False]), 1)
        for result in blocked.values():
            self.assertTrue(result.status.startswith("blocked"))
            self.assertEqual(runner.exit_status([True, result.passed]), 1)

    def test_examples_resolve_fixtures_from_the_repository_root(self):
        opts = SimpleNamespace(lunox=runner.RELEASE / "lunox", timeout=60)
        process = subprocess.CompletedProcess([], 0, b"live files.lua passed\n", b"")
        with patch.object(runner.Path, "is_file", return_value=True), \
             patch.object(subprocess, "run", return_value=process) as run:
            result = runner.example(opts, "live_files", [], b"live files.lua passed")
        self.assertTrue(result.passed)
        cwd = run.call_args.kwargs["cwd"]
        self.assertEqual(cwd / "target/reference/lua-5.5.1-tests", runner.SUITE)

    def test_internal_driver_rejects_skips_and_incomplete_shutdown(self):
        skipped = b"testC not active\n" + self.transcript()
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess(
                [], 0, skipped, b"")), self.assertRaisesRegex(SystemExit, "skipped internal"):
            native_cases.portable(runner.SUITE, "source with T", runner.RELEASE)
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess(
                [], 0, b"OK\n", b"")), self.assertRaisesRegex(SystemExit, "gc.lua failed"):
            native_cases.diagnostics(runner.RELEASE, runner.SUITE, ["gc"])

    def test_platform_probe_refuses_unknown_layouts(self):
        with self.assertRaises(ValueError):
            runner.files_platform(b"")
        with self.assertRaises(ValueError):
            runner.files_platform(runner.COMMAND_GUARD * 2)
        src = runner.COMMAND_GUARD + b"\nend\n"
        patched = runner.files_platform(src)
        self.assertTrue(patched.startswith(b"if false then"))
        self.assertEqual(patched.count(b"\n"), src.count(b"\n"))
        self.assertIn("T=nil;", runner.script("files-platform", False)[1])

    def test_isolated_execution_policy(self):
        for name in ("main", "files", "all", "heavy", "not-a-test"):
            with self.assertRaises(ValueError):
                runner.script(name, False)
        for name in ["all", *runner.EXTRA]:
            setup = runner.script(name, name == "all")[1]
            self.assertIn("os.execute=nil", setup)
            self.assertIn("io.popen=nil", setup)
            self.assertIn("_soft=false", setup)
            self.assertNotIn("_U=true", setup)


if __name__ == "__main__":
    unittest.main()
