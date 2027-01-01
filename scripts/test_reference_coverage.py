import io
import unittest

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