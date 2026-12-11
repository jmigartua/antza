#!/usr/bin/env python3
"""Score a method on the COD-transitions benchmark (Antza, N120): the area under the ROC curve on the held-out half,
P(a transition scores as likelier than a control) + 1/2 P(tie), with its 95 % percentile interval from 2 000 resamples
of compounds with their entries (seed 20261209), as paper A reports it. Standard library only.

SCORES is a CSV with the columns cod_id and score. By default a LOWER score means a likelier transition (a
displacement to a higher symmetry); --higher-is-likelier turns that round. An entry with no score, or the score «inf»,
is the least likely (a structure with no supergroup within reach).

usage: score.py SCORES.csv [--higher-is-likelier] [--split held|choose|all] [--json]
"""
import bisect
import csv
import json
import math
import random
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
B, SEED = 2000, 20261209


def entries():
    with open(HERE / "entries.csv", newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def auc(rows):
    """rows (label, score): P(transition below control) + 1/2 P(tie), counted exactly (a half-integer sum)."""
    neg = sorted(v for l, v in rows if l == 0)
    pos = [v for l, v in rows if l == 1]
    if not pos or not neg:
        return None
    s2 = 0  # twice the sum, an integer
    for p in pos:
        above = len(neg) - bisect.bisect_right(neg, p)
        ties = bisect.bisect_right(neg, p) - bisect.bisect_left(neg, p)
        s2 += 2 * above + ties
    return (s2 / 2) / (len(pos) * len(neg))


def interval(rows, b=B, seed=SEED):
    """rows (label, score, compound) → the area and its 95 % percentile interval over b compound resamples."""
    by = defaultdict(list)
    for r in rows:
        by[r[2]].append(r)
    keys = sorted(by)
    rng = random.Random(seed)
    aucs = []
    for _ in range(b):
        pick = [x for k in (rng.choice(keys) for _ in keys) for x in by[k]]
        a = auc([(l, v) for l, v, _ in pick])
        if a is not None:
            aucs.append(a)
    q = lambda p: sorted(aucs)[min(len(aucs) - 1, int(p * len(aucs)))]  # noqa: E731
    return auc([(l, v) for l, v, _ in rows]), [q(0.025), q(0.975)]


def score(path, higher=False, split="held"):
    with open(path, newline="", encoding="utf-8") as f:
        given = {r["cod_id"]: r["score"] for r in csv.DictReader(f)}
    rows, missing = [], 0
    for e in entries():
        if split != "all" and e["split"] != split:
            continue
        s = given.get(e["cod_id"], "")
        missing += s == ""
        # internally lower is likelier; no score (or «inf») is the least likely whichever way the method's scores run
        v = math.inf if s in ("", "inf") else (-float(s) if higher else float(s))
        rows.append((int(e["label"]), v, e["compound"]))
    a, ci = interval(rows)
    return {"split": split, "entries": len(rows), "transitions": sum(r[0] for r in rows),
            "controls": sum(1 - r[0] for r in rows), "compounds": len({r[2] for r in rows}), "missing_scores": missing,
            "auc": a, "auc_95": ci, "bootstrap": {"n": B, "seed": SEED}}


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a or a[0].startswith("-"):
        sys.exit(__doc__)
    split = a[a.index("--split") + 1] if "--split" in a else "held"
    r = score(a[0], "--higher-is-likelier" in a, split)
    if "--json" in a:
        print(json.dumps(r, indent=1))
    else:
        print(f"{r['split']}: {r['entries']} entries ({r['transitions']} transitions, {r['controls']} controls, "
              f"{r['compounds']} compounds; {r['missing_scores']} without a score)")
        print(f"AUC {r['auc']:.3f} (95 % interval {r['auc_95'][0]:.3f}–{r['auc_95'][1]:.3f}, {B} compound resamples)")
