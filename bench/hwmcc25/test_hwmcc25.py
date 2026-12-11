import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

import hwmcc25


class DepthEvidenceTest(unittest.TestCase):
    def test_keeps_both_depths_and_final_files(self):
        expected = {}

        def timed(_cmd, _budget, cwd, out, err):
            depth = 1 << len(expected)
            salt = (cwd / 'task.salt').read_bytes()
            self.assertIn(f'depth {depth}\n'.encode(), salt)
            stdout, rc = (
                (b'  p0 proved 0.01 s not applicable\n  p1 unknown 0.01 s pending\n', 3)
                if depth == 1 else (b'  p0 refuted 0.02 s witness\n', 1)
            )
            stderr = f'stderr at depth {depth}\n'.encode()
            out.write_bytes(stdout)
            err.write_bytes(stderr)
            expected[depth] = {'task.salt': salt, 'crisp.out': stdout, 'crisp.err': stderr}
            return rc, 0

        with tempfile.TemporaryDirectory() as tmp, patch.object(hwmcc25, 'timed', timed):
            job_dir = Path(tmp)
            job = {'crisp': 'unused', 'model': '/model.btor2', 'threads': 1}
            verdict, detail, _ = hwmcc25.crisp_deepen(job, job_dir, 'kind', 'word', time.monotonic() + 60)
            self.assertEqual(verdict, 'sat')
            self.assertTrue(detail.startswith('depth 2:'))
            attempts = list(job_dir.glob('steps-*'))
            self.assertEqual(len(attempts), 1)
            attempt = attempts[0]
            self.assertEqual({p.name for p in attempt.iterdir()}, {'depth-1', 'depth-2'})
            for depth in (1, 2):
                for name, contents in expected[depth].items():
                    self.assertEqual((attempt / f'depth-{depth}' / name).read_bytes(), contents)
            for name, contents in expected[2].items():
                self.assertEqual((job_dir / name).read_bytes(), contents)
