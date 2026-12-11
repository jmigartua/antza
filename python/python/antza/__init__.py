"""Antza from Python (N121): the engine's command called in process; every answer is its JSON card, as a dict.

    import antza
    antza.chain("structure.cif")              # the chain of minimal supergroups
    antza.pseudo("structure.cif")             # PSEUDO's cases (antza pseudo), as a dict
    print(antza.pseudo(text, as_text=True))   # the same in PSEUDO's own layout
    antza.run("version")                      # any subcommand, its standard output

A structure is a path, or the text of a CIF (or of PSEUDO's BCS format for `pseudo`). Nothing is written to disk and
nothing is sent anywhere. CrysFML's tables (LGPL-3, in antza/lgpl/) are read from the package's files at import.
"""
import json
import os
from importlib import resources

from . import _antza

__all__ = ["AntzaError", "run", "card", "version", "find", "supergroups", "chain", "displace_to", "pseudo", "fcalc"]

_TABLES = ("crysfml_xray_form.tsv", "crysfml_anomalous.tsv", "crysfml_neutron_b.tsv", "crysfml_anodes.tsv",
           "crysfml_fullprof_symbols.tsv")


def _provide():
    d = resources.files(__package__) / "lgpl"
    for name in _TABLES:
        _antza.provide_table(name, (d / name).read_text(encoding="utf-8"))


_provide()


class AntzaError(RuntimeError):
    """The command refused or failed: its message as it printed it."""


def run(*args, files=None):
    """Any subcommand with its arguments, as on the command line; `files` maps the paths the arguments name to their
    bytes or text. Returns the standard output; raises AntzaError with the command's message when it fails."""
    given = {k: (v.encode() if isinstance(v, str) else bytes(v)) for k, v in (files or {}).items()}
    code, out, err, _ = _antza.run([str(a) for a in args], given)
    if code != 0:
        raise AntzaError(err.strip() or f"antza {args[0] if args else ''}: exit {code}")
    return out


def card(*args, files=None):
    """A subcommand's JSON card as a dict."""
    return json.loads(run(*args, files=files))


def version():
    return card("version")["engine"]


def _structure(s, name="structure.cif"):
    """(the name the command reads it by, {name: bytes}) for a path or a structure's text."""
    if isinstance(s, (bytes, bytearray)):
        return name, {name: bytes(s)}
    s = os.fspath(s)
    if "\n" not in s and os.path.exists(s):
        base = os.path.basename(s)
        with open(s, "rb") as f:
            return base, {base: f.read()}
    return name, {name: s.encode()}


def find(structure, tolerance=1e-3):
    n, f = _structure(structure)
    return card("find", tolerance, n, files=f)


def supergroups(structure, strain=0.02, max_k=4, origin=None):
    n, f = _structure(structure)
    extra = ["--origin", origin] if origin else []
    return card("supergroups-of", strain, n, max_k, *extra, files=f)


def chain(structure, strain=0.02, displacement=1.0, depth=4, origin=None):
    n, f = _structure(structure)
    extra = ["--origin", origin] if origin else []
    return card("chain", strain, displacement, n, depth, *extra, files=f)


def displace_to(structure, supergroup, transformation="a,b,c;0,0,0", strain=0.02, origin=None, field=False):
    n, f = _structure(structure)
    extra = (["--origin", origin] if origin else []) + (["--field"] if field else [])
    return card("displace-to", strain, n, supergroup, transformation, *extra, files=f)


def pseudo(structure, tolerance=2.0, strain=0.1, max_k=4, to=None, origin=None, as_text=False):
    """PSEUDO's cases (`antza pseudo`): a dict, or PSEUDO's own layout with as_text=True. `to=(G, "P;p")` is PSEUDO's
    option 3, one supergroup and its transformation."""
    n, f = _structure(structure, "structure.bcs")
    extra = ["--strain", strain, "--index", max_k] + (["--to", to[0], to[1]] if to else []) + (["--origin", origin] if origin else [])
    if as_text:
        return run("pseudo", n, tolerance, *extra, files=f)
    return card("pseudo", n, tolerance, "--json", *extra, files=f)


def fcalc(structure, reflections, strain=0.02, max_k=4):
    """The deposited reflections against the model in H and averaged onto its nearest supergroup G (paper A's test)."""
    n, f = _structure(structure)
    r, g = _structure(reflections, "reflections.hkl")
    return card("fcalc", strain, n, r, max_k, files={**f, **g})
