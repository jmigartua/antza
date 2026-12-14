#!/usr/bin/env python3
"""Continuous replay (N123): a seeded sample of a paper's deposited chains computed again by a build of Antza and
compared node for node. It watches that sample (up to 30 chains, five fields of every node), not every published
number: a change outside the sample, or in an entry whose CIF cannot be had, is not seen (L0-04, L222).

The chains of paper A's ground truth (data/cod/n69/chains-0.06.jsonl, in the repository and in paper A's deposit) were
made by `antza chain 0.06 1.0 FILE 4`, each node kept as [type number, bound from the start, depth, largest and mean
displacement]. For each sampled entry the CIF is read from a local copy of the COD (data/cod/cif/…) or fetched once from
the COD into a cache folder, the chain is run with the given engine, and its nodes compared exactly.

usage: engine_replay.py [--chains FILE] [--n 30] [--seed 20261210] [--antza PATH] [--cache DIR] [--json]
       exit 1 when any sampled chain differs (an entry whose CIF cannot be had is counted, not failed)
"""
import json
import os
import random
import shutil
import subprocess
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STRAIN, DISP, DEPTH = "0.06", "1.0", "4"


def arg(name, default):
    a = sys.argv
    return a[a.index(name) + 1] if name in a else default


def engine():
    for p in (arg("--antza", ""), os.environ.get("ANTZA_BIN", ""), shutil.which("antza") or "",
              str(ROOT / "crates/target/release/antza")):
        if p and Path(p).exists():
            return p
    sys.exit("engine_replay: no antza build found (give --antza PATH or set ANTZA_BIN)")


def cif(cod, cache):
    rel = f"{cod[0]}/{cod[1:3]}/{cod[3:5]}/{cod}.cif"
    for base in (ROOT / "data/cod/cif", ROOT / "data/cod/full/cif", cache):
        p = base / rel
        if p.exists():
            return p
    p = cache / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    try:  # one file, once: the COD asks bulk users to be gentle, and the cache keeps it to once
        with urllib.request.urlopen(f"https://www.crystallography.net/cod/{cod}.cif", timeout=60) as r:
            p.write_bytes(r.read())
        return p
    except OSError:
        return None


def replay(chains, n, seed, antza, cache):
    rows = [json.loads(l) for l in Path(chains).read_text().splitlines() if l.strip()]
    rows = [r for r in rows if "nodes" in r]
    sample = random.Random(seed).sample(rows, min(n, len(rows)))
    same, differ, unavailable = 0, [], []
    for r in sample:
        p = cif(r["id"], cache)
        if p is None:
            unavailable.append(r["id"])
            continue
        out = subprocess.run([antza, "chain", STRAIN, DISP, str(p), DEPTH], capture_output=True, text=True, timeout=900)
        if out.returncode != 0:
            differ.append({"id": r["id"], "error": out.stderr.strip()[:200]})
            continue
        nodes = [[x["number"], x["bound_from_start"], x["depth"], x["max_displacement"], x["mean_displacement"]]
                 for x in json.loads(out.stdout)["nodes"]]
        if nodes == r["nodes"]:
            same += 1
        else:
            differ.append({"id": r["id"], "deposited": r["nodes"], "now": nodes})
    version = subprocess.run([antza, "version"], capture_output=True, text=True).stdout.strip()
    shown = Path(chains).resolve()
    shown = shown.relative_to(ROOT) if ROOT in shown.parents else shown   # a record carries no path of this machine
    return {"chains": str(shown), "engine": version, "sampled": len(sample), "seed": seed, "identical": same,
            "different": differ, "unavailable": unavailable}


if __name__ == "__main__":
    if "-h" in sys.argv or "--help" in sys.argv:
        sys.exit(__doc__)
    res = replay(arg("--chains", str(ROOT / "data/cod/n69/chains-0.06.jsonl")), int(arg("--n", "30")),
                 int(arg("--seed", "20261210")), engine(), Path(arg("--cache", str(ROOT / ".replay-cache"))))
    if "--json" in sys.argv:
        print(json.dumps(res, indent=1))
    else:
        print(f"{res['engine']}: {res['identical']} of {res['sampled'] - len(res['unavailable'])} sampled chains identical to the "
              f"deposited ones ({len(res['unavailable'])} CIFs not available)")
        for d in res["different"]:
            print(f"  DIFFERENT {d['id']}: {d.get('error') or d['now']}")
    sys.exit(1 if res["different"] else 0)
