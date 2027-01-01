"""Regression and failure cases for the documented interfaces."""

import gzip
import hashlib
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

from bicuboid import generate, read_mesh, verify_mesh

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"


class MeshTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.out = Path(folder.name) / "mesh.hex.gz"
        self.boundary = json.loads((EXAMPLES / "ten-faces.json").read_text())

    def test_six_construction_paths(self):
        expected = json.loads((EXAMPLES / "expected.json").read_text())
        self.assertEqual(
            sorted(row["cells"] for row in expected.values()), [2, 302, 395, 403, 490, 496]
        )
        for name, row in expected.items():
            with self.subTest(name=name):
                path = self.out.parent / (name + ".hex.gz")
                report = generate(EXAMPLES / name, path)
                contents = gzip.decompress(path.read_bytes())
                self.assertEqual(hashlib.sha256(contents).hexdigest(), row["sha256"])
                self.assertEqual(report.decompressed_sha256, row["sha256"])
                self.assertEqual(report.cells, row["cells"])
                self.assertEqual(report.outer_quads, 10)
                self.assertEqual(report.interior_quads, 3 * report.cells - 5)
                self.assertEqual(
                    sum(report.contacts_by_shared_vertices.values()),
                    report.cells * (report.cells - 1) // 2,
                )

    def test_star_block(self):
        expected = json.loads((EXAMPLES / "expected488.json").read_text())
        self.assertEqual(sorted(row["cells"] for row in expected.values()), [482, 488])
        for name, row in expected.items():
            with self.subTest(name=name):
                path = self.out.parent / (name + ".hex.gz")
                report = generate(EXAMPLES / name, path, bound=488)
                self.assertEqual(report.decompressed_sha256, row["sha256"])
                self.assertEqual((report.cells, report.outer_quads), (row["cells"], 10))
                self.assertGreater(report.min_corner_scaled_jacobian, 0)

    def test_smaller_bound_keeps_other_meshes(self):
        expected = json.loads((EXAMPLES / "expected.json").read_text())
        for name in ("S00-2.json", "S01-302.json", "S54-395.json", "S55-403.json"):
            with self.subTest(name=name):
                path = self.out.parent / (name + ".hex.gz")
                report = generate(EXAMPLES / name, path, bound=488)
                self.assertEqual(report.decompressed_sha256, expected[name]["sha256"])
        for bad in (0, 480, 490, 504):
            with self.subTest(bound=bad), self.assertRaises(ValueError):
                generate(self.boundary, self.out, bound=bad)
            self.assertFalse(self.out.exists())

    def test_expanded_illustration(self):
        mesh = EXAMPLES / "expanded.hex.gz"
        report = verify_mesh(EXAMPLES / "asymmetric.json", mesh)
        self.assertEqual((report.vertices, report.cells), (528, 496))
        vertices, cells = read_mesh(mesh)
        heights = [x - 2 * y + z - 1 for x, y, z in vertices]
        self.assertNotIn(0, heights)
        cut = sum(
            min(heights[i] for i in cell) < 0 < max(heights[i] for i in cell) for cell in cells
        )
        self.assertEqual(cut, 176)

    def test_permuted_boundary_and_reversed_cycles(self):
        order = [4, 10, 2, 0, 7, 1, 11, 8, 6, 5, 3, 9]
        faces = []
        for i, face in enumerate(reversed(self.boundary["faces"])):
            ids = [order.index(old) for old in face]
            k = i % 4
            ids = ids[k:] + ids[:k]
            faces.append(ids[::-1] if i % 2 else ids)
        boundary = dict(vertices=[self.boundary["vertices"][i] for i in order], faces=faces)
        report = generate(boundary, self.out)
        self.assertEqual((report.vertices, report.cells, report.outer_quads), (12, 2, 10))
        self.assertEqual(report, verify_mesh(self.boundary, self.out))
        self.assertTrue(all(isinstance(a, Fraction) for p in read_mesh(self.out)[0] for a in p))

    def test_invalid_input_leaves_no_output(self):
        v, f = self.boundary["vertices"], self.boundary["faces"]
        for bad in [
            v[:-1],
            v[:-1] + [v[0]],
            dict(vertices=v, faces=f[:-1] + [f[0]]),
            [["1", "1", "101/100"]] + v[1:],
            v[:4] + [[x + "/2", y + "/2", z] for x, y, z in v[4:8]] + v[8:],
            [[True, 1, 1]] + v[1:],
            [[1.0, 1, 1]] + v[1:],
            [["1/0", 1, 1]] + v[1:],
        ]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                generate(bad, self.out)
            self.assertFalse(self.out.exists())

    def test_exclusive_output_and_reverification(self):
        report = generate(self.boundary, self.out)
        saved = self.out.read_bytes()
        with self.assertRaises(FileExistsError):
            generate(self.boundary, self.out)
        self.assertEqual(saved, self.out.read_bytes())
        with self.assertRaises(ValueError):
            generate(self.boundary, self.out.with_suffix(".bad"))
        raw = self.out.with_suffix("")
        raw.write_bytes(gzip.decompress(saved))
        self.assertEqual(verify_mesh(self.boundary, raw), report)
        with self.assertRaises(ValueError):
            verify_mesh(EXAMPLES / "asymmetric.json", self.out)

    def test_rejects_corrupted_geometry(self):
        generate(self.boundary, self.out)
        lines = gzip.decompress(self.out.read_bytes()).splitlines()
        raw = self.out.with_suffix("")
        raw.write_bytes(b"\n".join(lines[:-1] + [lines[-2]]))
        # This file has valid indices but repeats an entire cell.
        self.assertEqual(len(read_mesh(raw)[1]), 2)
        with self.assertRaises(ValueError):
            verify_mesh(self.boundary, raw)
        for broken in (
            lines[:-1],
            lines + [b"extra"],
            [lines[0], b"0 1 2 0", *lines[2:]],
            [*lines[:-1], b"0 1 2 3 4 5 6 12"],
        ):
            raw.write_bytes(b"\n".join(broken))
            with self.assertRaises(ValueError):
                read_mesh(raw)

    def test_cli_json_and_optimisation_guard(self):
        args = ["-m", "bicuboid", str(EXAMPLES / "ten-faces.json"), str(self.out)]
        for flag in ("-O", "-OO"):
            p = subprocess.run(
                [sys.executable, flag, *args], cwd=ROOT, capture_output=True, text=True
            )
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("assertions", p.stderr)
            self.assertFalse(self.out.exists())
        p = subprocess.run(
            [sys.executable, *args], cwd=ROOT, capture_output=True, text=True, check=True
        )
        self.assertEqual(json.loads(p.stdout)["cells"], 2)
        p = subprocess.run(
            [sys.executable, *args, "--verify"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertEqual(json.loads(p.stdout)["outer_quads"], 10)
        self.out.unlink()
        for bound, code in (("488", 0), ("480", 2)):
            p = subprocess.run(
                [sys.executable, *args, "--bound", bound],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(p.returncode, code)
            self.assertEqual(self.out.exists(), code == 0)
            self.out.unlink(missing_ok=True)

    def test_exact_decimal_points_and_extreme_scale(self):
        # Geometry and acceptance must be independent of binary64 volume range.
        source = self.out.parent / "decimal.json"
        source.write_text(json.dumps(self.boundary).replace('"1"', "1.0").replace('"-1"', "-1.0"))
        self.assertEqual(generate(source, self.out).cells, 2)
        for exp in (200, -200):
            scaled = [
                [Fraction(x) * Fraction(10) ** exp for x in row]
                for row in self.boundary["vertices"]
            ]
            path = self.out.parent / f"scale{exp}.hex.gz"
            report = generate(scaled, path)
            self.assertEqual(report.cells, 2)
            self.assertEqual(report.min_corner_scaled_jacobian, 1.0)


if __name__ == "__main__":
    unittest.main()
