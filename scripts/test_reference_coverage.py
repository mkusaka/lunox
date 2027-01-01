from contextlib import redirect_stdout
import io
import unittest
from unittest.mock import patch

import entry_cases
from reference_coverage import summary


class ReferenceCoverage(unittest.TestCase):
    def test_upstream_only_does_not_count_overlapping_hits(self):
        def line(number, count, *branches):
            return dict(line_number=number, function_name='f', count=count,
                        branches=[{'count': n} for n in branches])

        compared = {'a.c': [line(1, 5, 4, 0), line(2, 0)]}
        upstream = {'a.c': [line(1, 7, 6, 1), line(2, 1)]}
        output = io.StringIO()
        summary(compared, upstream, output)
        self.assertEqual(output.getvalue().splitlines()[1:], [
            'a.c\t*\t1/2\t1/2\t1\t1',
            'a.c\tf\t1/2\t1/2\t1\t1',
        ])

    def test_entry_profile_excludes_plain_only_runs(self):
        cases = [('both', entry_cases.BOTH, 'compared'),
                 ('plain', entry_cases.PLAIN, 'plain only')]
        args = ['entry_cases.py', '--lua-only', '--lua', __file__, '--entry', __file__]
        with (patch('sys.argv', args), patch('entry_cases.CASES', cases),
              patch('entry_cases.signal.signal'),
              patch('entry_cases.shell', return_value=(0, b'', b'')) as shell,
              patch('entry_cases.terminal', return_value=([], 0)) as terminal,
              redirect_stdout(io.StringIO())):
            terminal.__name__ = 'terminal'
            self.assertEqual(entry_cases.main(), 0)
        self.assertEqual([call.args[1] for call in shell.call_args_list], ['compared'] * 2)
        self.assertEqual(terminal.call_count, 2)