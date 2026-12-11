"""N121 (L191): the Python package against the command line. Each call returns what `antza` prints for the same input
(the card's «file» and «hkl» fields apart, which name the files as each was given them): the chain of the course's Sr₂ScSbO₆, the
PSEUDO mode on a BaTiO₃-like structure in PSEUDO's text, and fcalc on a COD entry with its deposited reflections, which
reads CrysFML's tables handed over from the package's files; nothing is written to disk; a refusal is an exception.

Run with the package installed: python -m unittest discover -s python/tests   (ANTZA_BIN names the command to compare
with; by default the release build in Cargo's target folder)."""
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

import antza

ROOT = Path(__file__).resolve().parents[2]
BIN = os.environ.get("ANTZA_BIN", str(Path.home() / ".cargo/target/release/antza"))
COURSE = ROOT / "data/examples/course/sr2scsbo6/input_caseA_distorted_P21n.cif"
COD = ROOT / "data/examples/cod"
BCS = "99\n4.0 4.0 4.05 90 90 90\n4\nBa 1 1a 0 0 0\nTi 2 1b 0.5 0.5 0.45\nO 3 1b 0.5 0.5 0.02\nO 4 2c 0.5 0 0.53\n"


def cli(*args):
    r = subprocess.run([BIN, *map(str, args)], capture_output=True, text=True, check=True)
    return r.stdout


def without_file(d):
    """The card without the fields that name the input files as each caller gave them (a path, or a bare name)."""
    return {k: v for k, v in d.items() if k not in ("file", "hkl")}


class AgainstTheCommand(unittest.TestCase):
    def test_version(self):
        self.assertEqual(antza.version(), json.loads(cli("version"))["engine"])

    def test_chain(self):
        self.assertEqual(without_file(antza.chain(COURSE)), without_file(json.loads(cli("chain", 0.02, 1.0, COURSE, 4))))

    def test_chain_from_text(self):
        self.assertEqual(without_file(antza.chain(COURSE.read_text())), without_file(antza.chain(COURSE)))

    def test_pseudo(self):
        with tempfile.NamedTemporaryFile("w", suffix=".bcs", delete=False) as f:
            f.write(BCS)
        try:
            self.assertEqual(without_file(antza.pseudo(BCS)), without_file(json.loads(cli("pseudo", f.name, 2, "--json"))))
            self.assertEqual(antza.pseudo(BCS, as_text=True), cli("pseudo", f.name, 2))
        finally:
            os.unlink(f.name)

    def test_fcalc_reads_the_tables_from_the_package(self):
        cif, hkl = COD / "cod-2200255.cif", COD / "cod-2200255.hkl"
        self.assertEqual(without_file(antza.fcalc(cif, hkl)), without_file(json.loads(cli("fcalc", 0.02, cif, hkl, 4))))


class Behaviour(unittest.TestCase):
    def test_nothing_written_to_disk(self):
        before = set(os.listdir(tempfile.gettempdir()))
        antza.pseudo(BCS)
        self.assertEqual({x for x in set(os.listdir(tempfile.gettempdir())) - before if x.startswith("antza-")}, set())

    def test_a_refusal_is_an_exception(self):
        with self.assertRaises(antza.AntzaError):
            antza.run("displace-to", 0.02, "missing.cif", 225)

    def test_the_tables_are_files_of_the_package(self):
        from importlib import resources
        d = resources.files("antza") / "lgpl"
        self.assertTrue((d / "crysfml_xray_form.tsv").is_file() and (d / "COPYING.LESSER").is_file())


if __name__ == "__main__":
    unittest.main()
