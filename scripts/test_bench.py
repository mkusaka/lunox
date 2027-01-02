"""Exercise benchmark sampling and validation without building either VM."""
import io
import sys
import unittest
from contextlib import redirect_stdout
from types import SimpleNamespace
from unittest.mock import patch

import bench
import launch
import matched
import profile_cli


class LaunchTests(unittest.TestCase):
    @patch.object(profile_cli, "launch_sample")
    def test_pre_vm_probes_are_candidate_only(self, sample):
        sample.side_effect = range(24)
        rows = profile_cli.launch_boundaries("candidate")
        self.assertEqual(rows["order"], [0, 1, 2, 2, 1, 0] * 4)
        self.assertEqual(rows["samples"], list(range(24)))
        options = ["--help", "-v", "-", "-", "-v", "--help"] * 4
        self.assertEqual([call.args for call in sample.call_args_list],
                         [("candidate", option, b"") for option in options])

    @patch.object(profile_cli, "launch_sample")
    def test_unfiltered_launch_order(self, sample):
        sample.side_effect = range(64)
        rows = profile_cli.launch_rows("ref", "candidate")
        self.assertEqual(rows["order"], [0, 1, 1, 0] * 4)
        for i, label in enumerate(["version", "stdin", "source", "registers"]):
            self.assertEqual(rows[label], list(range(16 * i, 16 * i + 16)))
            calls = sample.call_args_list[16 * i:16 * i + 16]
            self.assertEqual([call.args[0] for call in calls],
                             ["ref", "candidate", "candidate", "ref"] * 4)
            self.assertEqual({call.args[1] for call in calls}, {"-v" if not i else "-"})


class FootprintTests(unittest.TestCase):
    def test_groups_and_sums_segments_without_paths(self):
        rows = [
            ("r-xp", "/bin/my cli", 32, 0),
            ("r--p", "/bin/my cli", 12, 0),
            ("r--p", "/bin/my cli", 8, 4),
            ("rw-p", "/bin/my cli", 4, 4),
            ("rw-p", "[heap]", 12, 12),
            ("rw-p", "[stack]", 8, 8),
            ("r-xp", "/lib/libc.so", 128, 0),
            ("rw-p", "", 4, 4),
        ]
        smaps = "".join(f"a000-d000 {mode} 0000 08:01 1 {path}\n"
                        f"Rss: {size} kB\nPrivate_Dirty: {dirty} kB\n"
                        for mode, path, size, dirty in rows)
        groups = launch.resident_kib(smaps, "/bin/my cli")
        self.assertEqual(groups["readonly"], {"rss": 20, "private_dirty": 4, "anonymous": 0})
        for label, size in [("code", 32), ("writable", 4), ("heap", 12), ("stack", 8),
                            ("libraries", 128), ("other", 4)]:
            self.assertEqual(groups[label]["rss"], size)
        self.assertIsNone(launch.resident_kib(smaps, "/missing"))

    def test_dirty_file_pages_need_not_be_private_copies(self):
        data = """a000-d000 r-xp 0000 08:01 1 /bin/tool
Rss: 12 kB
Private_Dirty: 12 kB
Anonymous: 4 kB
"""
        self.assertEqual(launch.resident_kib(data, "/bin/tool")["code"],
                         {"rss": 12, "private_dirty": 12, "anonymous": 4})

    def test_present_code_uses_only_own_executable_pages(self):
        import struct
        data = """2000-5000 r-xp 001000 08:01 1 /bin/owned cli
5000-6000 r--p 004000 08:01 1 /bin/owned cli
6000-7000 r-xp 005000 08:01 1 /bin/other
"""
        present = 1 << 63
        entries = (0, 0, present, 1 << 62, present, present, present)
        pagemap = io.BytesIO(struct.pack("=7Q", *entries))
        self.assertEqual(launch.present_code(data, "/bin/owned cli", pagemap, 4096), {1, 3})
        with self.assertRaises(ValueError):
            launch.present_code(data, "/bin/owned cli", io.BytesIO(), 4096)

    def test_residency_clips_aliases_and_non_aligned_executable_segments(self):
        headers = """LOAD 0x0 0x0 0x0 0x1000 0x1000 R 0x1000
LOAD 0x1800 0x3800 0x3800 0x2000 0x2000 R E 0x1000"""
        symbols = """0010 0020 t ignored
3800 1000 T lunox::vm::gc::trace
3800 1000 T lunox::vm::gc::alias
4800 0800 t std::hidden::name
5000 1000 t core::hidden::name
"""
        groups = launch.text_coverage(headers, symbols, {1, 3}, 4096)
        self.assertEqual(groups, {
            "lunox::vm::gc": {"total": 4096, "resident": 2048},
            "std": {"total": 2048, "resident": 0},
            "core": {"total": 2048, "resident": 2048},
        })
        self.assertEqual(launch.text_coverage(headers, "", set(), 4096), {})

    def test_missing_page_permissions_keep_rss_available(self):
        from pathlib import Path
        with patch.object(Path, "open", side_effect=PermissionError):
            self.assertIsNone(launch.resident_symbols(Path("tool"), "", Path("proc")))

    def test_unavailable_procfs(self):
        with patch.object(launch, "snapshot", side_effect=PermissionError):
            self.assertIsNone(launch.footprint(None))


class RelroTests(unittest.TestCase):
    image = """
  [ 8] .dynamic DYNAMIC 0000000000002810 001810 000210 10 WA 0 0 8
  [10] .got PROGBITS 0000000000002f00 001f00 000100 00 WA 0 0 8
  GNU_RELRO 0x001810 0x00002810 0x00002810 0x0007f0 0x0007f0 R 0x1
  0x000000000000001e (FLAGS) BIND_NOW
"""

    def test_layout_reports_memory_size_without_addresses(self):
        self.assertEqual(launch.image_layout(self.image), {".got": 256, "relro": 2032})

    def test_layout_preserves_cold_text_sizes(self):
        text = "  [13] .text PROGBITS 0000000000003000 002000 000300 00 AX 0 0 16\n"
        cold = "  [14] .text.unlikely PROGBITS 00003300 002300 000040 00 AX 0 0 16"
        self.assertEqual(launch.image_layout(text + cold), {".text": 768, ".text.unlikely": 64})

    def test_got_fits_exactly(self):
        self.assertTrue(launch.protected_relocations(self.image, 4096))
        self.assertFalse(launch.protected_relocations(self.image, 65536))

    def test_partial_trailing_page_is_writable(self):
        got_plt = "  [11] .got.plt PROGBITS 00003000 002000 000040 00 WA 0 0 8"
        self.assertFalse(launch.protected_relocations(self.image + got_plt, 4096))

    def test_fail_closed_without_segment_or_required_sections(self):
        for name in ("GNU_RELRO", ".got", ".dynamic"):
            with self.subTest(name=name):
                self.assertFalse(launch.protected_relocations(self.image.replace(name, ""), 4096))


def run_bench(sample, *args):
    output = io.StringIO()
    with patch.object(sys, "argv", ["bench.py", *args]), redirect_stdout(output), \
            patch.object(bench, "sample", side_effect=sample):
        bench.main()
    return output.getvalue().splitlines()


class Benchmark(unittest.TestCase):
    def test_default_baseline_and_sample_count(self):
        calls = []

        def sample(exe, source):
            calls.append(exe.name)
            return 1.0, b"ok"

        lines = run_bench(sample)
        self.assertEqual(lines[0], "case,reference_ms,lunox_ms,speedup")
        self.assertEqual([line.split(",")[0] for line in lines[1:-1]],
                         ["startup", "sum", "table", "calls", "strings"])
        # One independent C result, one warmup pair and eleven measured pairs.
        self.assertEqual(calls.count("lua"), 5 * 13)
        self.assertEqual(calls.count("lunox"), 5 * 12)

    def test_mismatch_aborts_even_if_both_register_vms_agree(self):
        # Check warmup, later results from each VM and a shared dump/load error.
        for failures in ({2}, {7}, {8}, set(range(1, 9))):
            with self.subTest(failures=failures):
                index = iter(range(9))

                def sample(exe, source):
                    return 1.0, b"bad" if next(index) in failures else b"ok"

                with self.assertRaisesRegex(SystemExit, "result mismatch in identity"):
                    run_bench(sample, "--paths", "--registers", "--samples", "3")

    def test_cpu_medians_exclude_warmup_and_preserve_pairing(self):
        cpu = 0
        # First C call is the untimed output oracle.
        times = {"lua": iter([1000, 800, 9, 7, 3]),
                 "candidate": iter([900, 11, 15, 5])}

        def sample(exe, source):
            nonlocal cpu
            cpu += next(times[exe.name])
            return (2.0 if exe.name == "lua" else 4.0), b"ok"

        def usage(which):
            self.assertEqual(which, -1)
            return SimpleNamespace(ru_utime=cpu / 4000, ru_stime=3 * cpu / 4000)

        resource = SimpleNamespace(RUSAGE_CHILDREN=-1, getrusage=usage)
        with patch.dict(sys.modules, resource=resource), \
                patch.object(bench, "CASES", {"single": "print(1)"}):
            rows = run_bench(sample, "--cpu", "--samples", "3", "--lunox", "candidate")
        self.assertTrue(rows[0].endswith(",reference_cpu_ms,lunox_cpu_ms"))
        self.assertEqual(rows[1], "single,2.0000,4.0000,0.500,7.0000,11.0000")
        self.assertEqual(rows[2], "geometric mean speedup: 0.500")

    def test_raw_measurements_exclude_warmups_and_oracle(self):
        import qualify
        samples = {"source": [], "registers": []}
        with patch.object(bench, "sample", side_effect=lambda exe, body:
                          (2.125001 if exe.name == "lua" else 1.3, b"ok")), redirect_stdout(io.StringIO()):
            rounds = matched.measure(samples)
        self.assertTrue(qualify.gate["reproduces"](rounds, samples))
        self.assertEqual(samples["source"][1]["startup"], [[2125001] * 21, [1300000] * 21])

    def test_matched_evidence_uses_consecutive_pairs(self):
        with patch.object(bench, "main", side_effect=range(6)) as run, redirect_stdout(io.StringIO()):
            samples = {"source": [], "registers": []}
            result = matched.measure(samples)
        self.assertEqual(len({id(c.kwargs["wall_ns"]) for c in run.call_args_list}), 6)
        self.assertEqual(result, {"source": [0, 2, 4], "registers": [1, 3, 5]})
        args = ["--samples", "21", "--cpu"]
        self.assertEqual([call.args[0] for call in run.call_args_list],
                         [args, [*args, "--registers"]] * 3)

    def test_path_modes_share_bodies_and_unwrapped_oracle(self):
        self.check_case_group("--paths", bench.PATH_CASES,
                              ["identity", "literal", "duplicate", "increment", "nested",
                               "side_effect", "unpack_sparse", "unpack_index"])

    def test_general_modes_share_bodies_and_unwrapped_oracle(self):
        self.check_case_group("--general", bench.GENERAL_CASES,
                              ["fib", "while_sum", "sum_if", "sieve", "sort", "concat",
                               "fields", "float", "gsub"])

    def check_case_group(self, group_flag, cases, names):
        for flags in ([], ["--registers"]):
            calls = []

            def sample(exe, source):
                calls.append((exe.name, source))
                return 1.0, b"ok"

            lines = run_bench(sample, group_flag, "--samples", "3", *flags)
            self.assertEqual([row.split(",")[0] for row in lines[1:-1]], names)
            self.assertEqual(len(calls), len(names) * 9)
            for i, name in enumerate(names):
                body = cases[name]
                group = calls[9 * i:9 * i + 9]
                self.assertEqual(group[0], ("lua", body))
                timed = f"assert(load(string.dump(function() {body} end)))()" if flags else body
                order = ("lua", "lunox", "lunox", "lua") * 2
                self.assertEqual(group[1:], [(exe, timed) for exe in order])


if __name__ == "__main__":
    unittest.main()
