"""Check batch boundaries and exact output comparison without two interpreters."""
from subprocess import CompletedProcess
import unittest
from unittest.mock import patch

from edge_cases import batch_source, compare


class BatchTests(unittest.TestCase):
    def test_separates_lua_calls(self):
        source = batch_source(['print(1)', 'print(2)'])
        self.assertIn(b'end)();\nprint("\\1edge:1\\2");\n(function()', source)

    def test_localizes_binary_output_difference(self):
        marker = b'\x01edge:'
        reference = marker + b'0\x02\n\x00\n' + marker + b'1\x02\nvalue\n'
        lunox = reference.replace(b'value', b'Value')
        with patch('edge_cases.invoke', side_effect=[
            CompletedProcess([], 0, b'\x1bLua\x55', b''),
            CompletedProcess([], 0, reference, b''),
            CompletedProcess([], 0, lunox, b''),
        ]) as invoke:
            rows, _ = compare('.', 'lua', 'lunox', ['print(1)', 'print(2)'], (), True, lua_setup='setup')
        self.assertEqual([call.args[1] for call in invoke.call_args_list], ['setup', 'lua', 'lunox'])
        self.assertEqual(rows, [(1, b'1\x02\nvalue\n', b'1\x02\nValue\n')])
        self.assertEqual(invoke.call_args_list[1].args[2], invoke.call_args_list[2].args[2])

    def test_full_trace_required(self):
        a = CompletedProcess([], 0, b'\x01edge:0\x02\n', b'')
        for b in (CompletedProcess([], 0, b'', b''), CompletedProcess([], 0, a.stdout, b'warning'),
                  CompletedProcess([], 1, a.stdout, b'')):
            with self.subTest(b=b), patch('edge_cases.invoke', side_effect=[a, b]):
                rows, _ = compare('.', 'lua', 'lunox', ['print(1)'], (), False)
                self.assertIsNone(rows)


if __name__ == '__main__':
    unittest.main()
