#!/usr/bin/env python3
"""Antza's timings: the Lean library and checker built module by module, and every checker family on its shipped
inputs against the engine command that makes them, each command repeated, with wall time, CPU time (user + sys) and
peak memory, and the machine they ran on. One JSON record.

It runs on a GitHub runner on every release (.github/workflows/timings.yml), where the numbers printed in the paper on
the certificate checker come from, and on a working computer at low priority (--nice) as a CPU-time cross-check:
CPU time is the quantity to compare the checker with the engine; wall time is reported, and on a machine in use it is
taken under load.

    python3 timings/antza_timings.py run --tree . --antza crates/target/release/antza --out-dir .
    python3 timings/antza_timings.py run --tree . --build-engine --out-dir .           # the engine built and timed too
    python3 timings/antza_timings.py run --tree . --antza BIN --antzalean BIN --subset tiny --out-dir /tmp/t

How each quantity is taken (also written into the record, under `how`):
- one command at a time, sequentially; each repeated --reps times after one warm-up run (rep 0, recorded, left out of
  the summaries: a cold file cache);
- wall time: time.perf_counter around the command;
- CPU time: user + sys of the command's whole process tree (the RUSAGE_CHILDREN difference across the command, which
  counts every descendant the command waited for);
- peak memory: the peak resident set of the command's own process (wait4), in bytes on every system;
- the 1-minute load average before and after each run, and the busiest other processes (ps) before it.
The Lean builds run in scratch copies of lean/ with no .lake folder (the tree's own build folder is never touched).

Python 3.9 or later, standard library only.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import platform
import re
import resource
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

FORMAT = "antza-timings/1"
REPS = 5
LEAN_REPS = 5
BATCH = 77          # the deposit's 631 outputs checked 77 at a time, as its own rerun did
TOP = 5             # the busiest other processes recorded before each run
P21N = "data/examples/course/sr2scsbo6/input_caseA_distorted_P21n.cif"
FM3M = "data/examples/course/sr2scsbo6/input_caseA_parent_Fm-3m.cif"

# The checker families: (id, checker arguments, engine arguments or None, why the engine is not timed). The checker
# command lines are those of the checks on the shipped tables (the Makefile's `check`, and the authors' check-exact);
# the engine command lines are those that wrote the inputs. "{course}" is a folder given by --input-dir course=PATH
# (the course's mode files, not distributed). A family whose input is not in the tree is recorded as skipped.
NO_ENGINE_PY = "the input is made by a Python tool around the engine, not by one engine command; not timed"
NO_ENGINE_C15 = "certificates written by the engine on a structure of the COD (case C15), not by a table command; not timed"
FAMILIES = [
    ("groups", ["groups", "data/groups.json"], ["groups"], None),
    ("inclusions.certs", ["certs", "data/inclusions.json"], ["inclusions"], None),
    ("inclusions.mutants", ["mutants", "data/inclusions.json"], None, "same input as inclusions.certs (its engine timed there)"),
    ("sublattices", ["sublattices", "data/sublattices.json"], ["sublattices", "4"], None),
    ("transforms", ["transforms", "data/transforms.json"], ["transforms"], None),
    ("normalisers", ["normalisers", "data/normalisers.json"], ["normalisers"], None),
    ("maximal_t.certs", ["certs", "data/maximal_t.json"], ["maximal-t"], None),
    ("maximal_k.kcerts", ["kcerts", "data/maximal_k.json"], ["maximal-k", "4"], None),
    ("identify", ["transforms", "data/identify.json"], ["identify"], None),
    ("domains", ["domains", "data/domains.json"], ["domains", "4"], None),
    ("folding.sr2scsbo6", ["certs", "data/examples/sr2scsbo6_folding.json"],
     ["folding", FM3M, P21N, "1/2a+1/2b,-1/2a+1/2b,c"], None),
    ("folding.course", ["certs", "data/folding.json"], ["folding-all", "{course}/0_*.txt"], None),
    ("supergroups.certs", ["certs", "data/supergroups.json"], ["supergroups", "4"], None),
    ("isotropy_cases.domains", ["domains", "data/isotropy_cases.json"], None, NO_ENGINE_PY),
    ("isotropy_folding.certs", ["certs", "data/isotropy_folding.json"], None, NO_ENGINE_PY),
    ("folding_million.certs", ["certs", "data/folding_million.json"], None, NO_ENGINE_PY),
    ("sublattices.complete", ["complete", "data/groups.json", "data/sublattices.json"], None, "engine timed in sublattices"),
    ("sublattices_primitive", ["sublattices", "data/sublattices-primitive.json"], ["sublattices-primitive", "4"], None),
    ("sublattices_primitive.complete", ["complete-primitive", "data/groups.json", "data/sublattices-primitive.json"], None,
     "engine timed in sublattices_primitive"),
    ("cross_sublattices", ["cross-sublattices", "data/groups.json", "data/sublattices-primitive.json", "data/sublattices.json"],
     None, "engine timed in sublattices and sublattices_primitive"),
    ("maxt_complete", ["maxt-complete", "data/groups.json", "data/maximal_t.json"], None, "engine timed in maximal_t.certs"),
    ("p21n.supergroups_complete", ["supergroups-complete", "data/examples/sr2scsbo6_p21n_supergroups.json"],
     ["supergroups-of", "0.02", P21N], None),
    ("p21n.certs", ["certs", "data/examples/sr2scsbo6_p21n_supergroups.json"], None, "engine timed in p21n.supergroups_complete"),
    ("closure_mutants", ["closure-mutants", "data/groups.json", "data/normalisers.json", "data/transforms.json",
                         "data/domains.json", "data/maximal_t.json", "data/examples/sr2scsbo6_p21n_supergroups.json",
                         "--kcerts", "data/maximal_k.json"], None, "reads the lists above; no engine output of its own"),
    ("c15.2108194.certs", ["certs", "data/c15/certs-2108194.json"], None, NO_ENGINE_C15),
    ("c15.2225167.certs", ["certs", "data/c15/certs-2225167.json"], None, NO_ENGINE_C15),
]
NO_ENGINE_SCAN = "the scan of 26 101 COD entries (its COD files are not distributed); not rerun"
NO_ENGINE_SAMPLE = "the engine's 631 runs need the sample's input structures, which are not distributed"
TINY = ("groups", "transforms")


def deposit_families(tree: Path, tiny: bool = False):
    """Paper L's data deposit (data/paper-l): the scan's certificate parts, the candidate certificates, the 631
    outputs in batches of 77."""
    fams = []
    if not tiny:
        for p in sorted((tree / "data/paper-l/scan/certs").glob("part-*.json")):
            fams.append(("deposit.scan." + p.stem, ["certs", "data/paper-l/scan/certs/" + p.name], None, NO_ENGINE_SCAN))
        fams.append(("deposit.candidates", ["certs", "data/paper-l/sample/candidate-certificates.json"], None,
                     NO_ENGINE_SAMPLE))
    outs = sorted((tree / "data/paper-l/sample/outputs").glob("*.json"))
    size = BATCH
    if tiny:
        outs, size = outs[:2], 2
    for i in range(0, len(outs), size):
        names = ["data/paper-l/sample/outputs/" + o.name for o in outs[i:i + size]]
        fams.append(("deposit.sample.batch%02d" % (i // size + 1), ["supergroups-complete", *names], None, NO_ENGINE_SAMPLE))
    return fams


# ---------------------------------------------------------------------------------------------------- small helpers

def sha256(path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def now() -> str:
    return dt.datetime.now().astimezone().isoformat(timespec="seconds")


def sh(cmd, cwd=None, env=None) -> str:
    """A command's output, for describing the machine: never fatal."""
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd, env=env, timeout=600)
        return (r.stdout.strip() or r.stderr.strip())
    except Exception as e:
        return "unavailable: %s" % e


def maxrss_bytes(ru_maxrss: int, system: str = None) -> int:
    """ru_maxrss is in bytes on macOS and in kilobytes on Linux (getrusage(2) on each)."""
    system = system or platform.system()
    return int(ru_maxrss) * (1 if system == "Darwin" else 1024)


def workspace_version(tree: Path) -> str:
    """The version in crates/Cargo.toml's [workspace.package]."""
    text = (tree / "crates/Cargo.toml").read_text()
    m = re.search(r"^\[workspace\.package\][^\[]*?^version\s*=\s*\"([^\"]+)\"", text, re.M | re.S)
    if not m:
        raise ValueError("no [workspace.package] version in crates/Cargo.toml")
    return m.group(1)


# ---------------------------------------------------------------------------------------------------- processes

def processes():
    """[(pid, ppid, pcpu, name)] of every process (POSIX `ps -A`, on Linux and macOS)."""
    out = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,pcpu=,comm="], capture_output=True, text=True).stdout
    rows = []
    for line in out.splitlines():
        parts = line.split(None, 3)
        if len(parts) < 4:
            continue
        try:
            rows.append((int(parts[0]), int(parts[1]), float(parts[2]), os.path.basename(parts[3].strip())))
        except ValueError:
            continue
    return rows


def others_top(rows, own_pid: int, n: int = TOP):
    """The n busiest processes that are not own_pid or its descendants, by %CPU as ps reports it."""
    parent = {r[0]: r[1] for r in rows}

    def ours(pid):
        for _ in range(64):
            if pid == own_pid:
                return True
            if pid not in parent or pid == 0:
                return False
            pid = parent[pid]
        return False
    rest = [r for r in rows if not ours(r[0])]
    rest.sort(key=lambda r: -r[2])
    return [{"pid": r[0], "name": r[3], "pcpu": r[2]} for r in rest[:n]]


def load1() -> float:
    return round(os.getloadavg()[0], 2)


# ---------------------------------------------------------------------------------------------------- measuring

def timed(cmd, cwd, env, scratch: Path, stdout_path=None, top=True) -> dict:
    """Run one command: wall time, CPU time of its process tree, its own peak memory, exit code, output tail."""
    so = Path(stdout_path) if stdout_path else scratch / ".timings-stdout"
    se = scratch / ".timings-stderr"
    rec = {"cmd": [str(c) for c in cmd], "start": now(), "load1_before": load1()}
    if top:
        try:
            rec["top_before"] = others_top(processes(), os.getpid())
        except Exception as e:      # a description of the machine, never fatal
            rec["top_before"] = "unavailable: %s" % e
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with open(so, "wb") as fo, open(se, "wb") as fe:
        t0 = time.perf_counter()
        try:
            p = subprocess.Popen([str(c) for c in cmd], cwd=str(cwd), env=env, stdout=fo, stderr=fe)
        except OSError as e:
            rec.update({"exit": None, "error": str(e)})
            return rec
        _, status, ru = os.wait4(p.pid, 0)
        wall = time.perf_counter() - t0
    p.returncode = os.waitstatus_to_exitcode(status)      # reaped here: Popen must not wait for it again
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    user, sys_ = after.ru_utime - before.ru_utime, after.ru_stime - before.ru_stime
    rec.update({"exit": p.returncode, "wall_s": round(wall, 4), "user_s": round(user, 4),
                "sys_s": round(sys_, 4), "cpu_s": round(user + sys_, 4),
                "maxrss_bytes": maxrss_bytes(ru.ru_maxrss), "end": now(), "load1_after": load1()})
    if stdout_path:
        rec["stdout_sha256"] = sha256(so)
        rec["stdout_bytes"] = so.stat().st_size
    else:
        text = so.read_bytes().decode("utf-8", "replace")
        rec["stdout_tail"] = text[-1500:] if text else None
        so.unlink()
    err = se.read_bytes().decode("utf-8", "replace")
    se.unlink()
    if err:
        rec["stderr_tail"] = err[-400:]
    return rec


def stats(xs) -> dict:
    return {"median": round(statistics.median(xs), 4), "min": round(min(xs), 4), "max": round(max(xs), 4),
            "spread": round(max(xs) - min(xs), 4)}


def summary(runs) -> dict:
    """Over the successful runs that are not warm-ups: wall and CPU time (median, min, max, spread = max - min),
    user and sys medians, peak memory (median, max), the load average before each run (median)."""
    ok = [r for r in runs if r.get("exit") == 0 and not r.get("warmup")]
    if not ok:
        return {"n": 0, "failed": len([r for r in runs if r.get("exit") != 0])}
    m = [r["maxrss_bytes"] for r in ok]
    return {"n": len(ok), "wall_s": stats([r["wall_s"] for r in ok]), "cpu_s": stats([r["cpu_s"] for r in ok]),
            "user_median_s": round(statistics.median([r["user_s"] for r in ok]), 4),
            "sys_median_s": round(statistics.median([r["sys_s"] for r in ok]), 4),
            "maxrss_median_bytes": int(statistics.median(m)), "maxrss_max_bytes": max(m),
            "load1_before_median": round(statistics.median([r["load1_before"] for r in ok]), 2),
            "failed": len([r for r in runs if r.get("exit") != 0])}


def expand(args, tree: Path, inputs: dict):
    """Arguments with data/ paths made absolute in the tree and {name} folders resolved (globs sorted).
    None when a {name} folder was not given or a data/ file is missing (the family is then skipped)."""
    res = []
    for a in args:
        m = re.match(r"^\{(\w+)\}/(.*)$", a)
        if m:
            base = inputs.get(m.group(1))
            if not base:
                return None
            hits = sorted(str(p) for p in Path(base).glob(m.group(2)))
            if not hits:
                return None
            res += hits
        elif a.startswith("data/"):
            if not (tree / a).is_file():
                return None
            res.append(str(tree / a))
        else:
            res.append(a)
    return res


def missing_inputs(args, tree: Path, inputs: dict):
    out = []
    for a in args:
        m = re.match(r"^\{(\w+)\}/", a)
        if m and not inputs.get(m.group(1)):
            out.append(a + " (folder not given: --input-dir %s=PATH)" % m.group(1))
        elif a.startswith("data/") and not (tree / a).is_file():
            out.append(a)
    return out


def lean_modules(lean: Path):
    """The library's modules in an order where each comes after those it imports (Antza.* first, then Antza)."""
    mods = {"Antza." + p.stem: p for p in sorted((lean / "Antza").glob("*.lean"))}
    mods["Antza"] = lean / "Antza.lean"
    deps = {}
    for m, p in mods.items():
        imps = re.findall(r"^\s*import\s+([\w.\s]+?)\s*$", p.read_text(), re.M)
        deps[m] = sorted(n for n in set(" ".join(imps).split()) if n in mods)
    order, done = [], set()

    def visit(m, stack=()):
        if m in done:
            return
        if m in stack:
            raise ValueError("import cycle at " + m)
        for d in deps[m]:
            visit(d, stack + (m,))
        done.add(m)
        order.append(m)
    for m in sorted(mods):
        visit(m)
    return order, deps


def fresh_lean(src: Path, dest: Path):
    """A copy of lean/ without its build folder, the Mathlib bridge (a package of its own) or hidden files."""
    if dest.exists():
        shutil.rmtree(dest)
    shutil.copytree(src, dest, ignore=lambda d, names: [n for n in names if n.startswith(".") or
                                                       (Path(d) == src and n == "bridge")])


def measure_lean(tree: Path, work: Path, env: dict, reps: int, tiny: bool, record: dict, log):
    """Per repetition, from a clean copy each time: the whole default build (`lake build`, parallel), then
    `lake build <module>` one module at a time in import order and `lake build antzalean` (the checker's C
    compilation and link), then a no-op build (lake's own start-up and trace check)."""
    res = record["lean"]
    src = tree / "lean"
    order, deps = lean_modules(src)
    targets = order[:1] if tiny else order + ["antzalean"]
    lake = shutil.which("lake", path=env["PATH"]) or "lake"
    res.update({"modules_in_order": order, "imports": deps, "targets_measured": targets, "reps": reps,
                "whole_build": [], "per_module": []})
    # the toolchain named in lean-toolchain, fetched by elan if needed: outside every timing
    probe = work / "lean-probe"
    fresh_lean(src, probe)
    res["toolchain_fetch"] = timed([lake, "--version"], probe, env, work, top=False)
    res["lake_version"] = (res["toolchain_fetch"].get("stdout_tail") or "").strip()
    res["lean_version"] = sh([lake, "env", "lean", "--version"], cwd=probe, env=env)
    res["lean_toolchain"] = (src / "lean-toolchain").read_text().strip()
    shutil.rmtree(probe)
    for rep in range(1, reps + 1):
        if not tiny:
            d = work / "lean-whole"
            fresh_lean(src, d)
            r = timed([lake, "build"], d, env, work)
            r["rep"] = rep
            res["whole_build"].append(r)
            if r.get("exit") != 0:
                record["failures"].append({"where": "lean whole build rep %d" % rep, "exit": r.get("exit"),
                                           "stderr_tail": r.get("stderr_tail"), "stdout_tail": r.get("stdout_tail")})
            log("lean whole build rep %d: wall %s s, cpu %s s, exit %s" % (rep, r.get("wall_s"), r.get("cpu_s"), r.get("exit")))
            shutil.rmtree(d)
        d = work / "lean-modules"
        fresh_lean(src, d)
        per = {"rep": rep, "modules": []}
        for t in targets:
            r = timed([lake, "build", t], d, env, work)
            r["target"] = t
            per["modules"].append(r)
            if r.get("exit") != 0:
                record["failures"].append({"where": "lean %s rep %d" % (t, rep), "exit": r.get("exit"),
                                           "stderr_tail": r.get("stderr_tail"), "stdout_tail": r.get("stdout_tail")})
        per["sum_wall_s"] = round(sum(m.get("wall_s", 0) for m in per["modules"]), 3)
        per["sum_cpu_s"] = round(sum(m.get("cpu_s", 0) for m in per["modules"]), 3)
        noop = timed([lake, "build", targets[0]], d, env, work)
        noop["target"] = targets[0] + " (already built: lake's own overhead)"
        per["noop"] = noop
        res["per_module"].append(per)
        log("lean per-module rep %d: sum wall %s s, sum cpu %s s" % (rep, per["sum_wall_s"], per["sum_cpu_s"]))
        built = d / ".lake/build/bin/antzalean"
        if built.exists() and rep == reps:
            (work / "bin").mkdir(exist_ok=True)
            shutil.copy2(built, work / "bin/antzalean")
            res["built_checker_sha256"] = sha256(built)
        if rep < reps:
            shutil.rmtree(d)
    res["per_module_summary"] = {t: summary([m for per in res["per_module"] for m in per["modules"] if m["target"] == t])
                                 for t in targets}
    res["whole_build_summary"] = summary(res["whole_build"])
    res["noop_summary"] = summary([per["noop"] for per in res["per_module"]])
    res["per_module_sum_summary"] = {
        "wall_s": stats([per["sum_wall_s"] for per in res["per_module"]]) if res["per_module"] else None,
        "cpu_s": stats([per["sum_cpu_s"] for per in res["per_module"]]) if res["per_module"] else None}


def measure_families(tree: Path, work: Path, checker: str, engine, env: dict, reps: int, fams, inputs: dict,
                     record: dict, log, flush):
    outdir = work / "engine-out"
    outdir.mkdir(exist_ok=True)
    for fid, cargs, eargs, why in fams:
        fam = {"id": fid, "checker": {"args": cargs}}
        cexp = expand(cargs, tree, inputs)
        if cexp is None:
            fam["skipped"] = "input not in this tree: " + ", ".join(missing_inputs(cargs, tree, inputs))
            record["families"].append(fam)
            log("%s skipped (%s)" % (fid, fam["skipped"]))
            continue
        fam["checker"]["inputs_sha256"] = {a: sha256(tree / a) for a in cargs if a.startswith("data/")}
        if eargs and engine:
            eexp = expand(eargs, tree, inputs)
            if eexp is None:
                fam["engine"] = {"args": eargs, "not_timed": "input not in this tree: " +
                                 ", ".join(missing_inputs(eargs, tree, inputs))}
            else:
                outp = outdir / (fid + ".json")
                recorded = next((a for a in cargs if a.startswith("data/")), None)
                fam["engine"] = {"args": eargs, "runs": [], "output_compared_with": recorded}
                for rep in range(reps + 1):        # rep 0: a warm-up (the file cache), recorded, not summarised
                    r = timed([engine] + eexp, tree, env, work, stdout_path=str(outp))
                    r.update({"rep": rep, "warmup": rep == 0})
                    fam["engine"]["runs"].append(r)
                    if r.get("exit") != 0:
                        record["failures"].append({"where": "engine " + fid, "exit": r.get("exit"),
                                                   "stderr_tail": r.get("stderr_tail")})
                last = fam["engine"]["runs"][-1]
                if recorded and last.get("stdout_sha256"):
                    fam["engine"]["output_equals_shipped_input"] = last["stdout_sha256"] == sha256(tree / recorded)
                fam["engine"]["summary"] = summary(fam["engine"]["runs"])
        elif eargs:
            fam["engine"] = {"args": eargs, "not_timed": "no engine binary given"}
        else:
            fam["engine"] = {"not_timed": why}
        fam["checker"]["runs"] = []
        for rep in range(reps + 1):
            r = timed([checker] + cexp, tree, env, work)
            r.update({"rep": rep, "warmup": rep == 0})
            fam["checker"]["runs"].append(r)
            if r.get("exit") != 0:
                record["failures"].append({"where": "checker " + fid, "exit": r.get("exit"),
                                           "stdout_tail": r.get("stdout_tail"), "stderr_tail": r.get("stderr_tail")})
        fam["checker"]["summary"] = summary(fam["checker"]["runs"])
        record["families"].append(fam)
        cs, es = fam["checker"]["summary"], fam["engine"].get("summary", {})
        log("%s: checker cpu %s s (wall %s s); engine cpu %s s" % (
            fid, cs.get("cpu_s", {}).get("median"), cs.get("wall_s", {}).get("median"),
            es.get("cpu_s", {}).get("median") if es else None))
        flush()


def table(record: dict):
    """One row per family: the checker's and the engine's median CPU and wall time (the record's own summary)."""
    rows = []
    for f in record.get("families", []):
        if f.get("skipped"):
            continue
        c = f["checker"]["summary"]
        e = f.get("engine", {}).get("summary")
        rows.append({"id": f["id"], "checker_cpu_median_s": c.get("cpu_s", {}).get("median"),
                     "checker_cpu_min_s": c.get("cpu_s", {}).get("min"),
                     "checker_wall_median_s": c.get("wall_s", {}).get("median"),
                     "checker_maxrss_max_bytes": c.get("maxrss_max_bytes"),
                     "engine_cpu_median_s": e.get("cpu_s", {}).get("median") if e else None,
                     "engine_cpu_min_s": e.get("cpu_s", {}).get("min") if e else None,
                     "engine_wall_median_s": e.get("wall_s", {}).get("median") if e else None,
                     "engine_maxrss_max_bytes": e.get("maxrss_max_bytes") if e else None,
                     "engine_not_timed": f.get("engine", {}).get("not_timed")})
    return rows


# ---------------------------------------------------------------------------------------------------- the machine

def _read(path):
    try:
        return Path(path).read_text()
    except OSError:
        return ""


def machine() -> dict:
    system = platform.system()
    m = {"system": system, "machine": platform.machine(), "kernel": platform.release(), "python": sys.version.split()[0],
         "logical_cpus": os.cpu_count()}
    if hasattr(os, "sched_getaffinity"):
        m["usable_cpus"] = len(os.sched_getaffinity(0))
    if system == "Linux":
        info = _read("/proc/cpuinfo")
        mm = re.search(r"^model name\s*:\s*(.+)$", info, re.M)
        m["cpu_model"] = mm.group(1).strip() if mm else platform.processor()
        cores = {(a, b) for a, b in re.findall(r"physical id\s*:\s*(\d+).*?core id\s*:\s*(\d+)", info, re.S)}
        m["physical_cores"] = len(cores) or None
        mem = re.search(r"^MemTotal:\s*(\d+)\s*kB", _read("/proc/meminfo"), re.M)
        m["memory_bytes"] = int(mem.group(1)) * 1024 if mem else None
        osr = re.search(r'^PRETTY_NAME="?([^"\n]+)', _read("/etc/os-release"), re.M)
        m["os"] = osr.group(1) if osr else "Linux"
        m["lscpu"] = sh(["lscpu"])[:1500]
    elif system == "Darwin":
        m["cpu_model"] = sh(["sysctl", "-n", "machdep.cpu.brand_string"])
        m["physical_cores"] = sh(["sysctl", "-n", "hw.physicalcpu"])
        m["memory_bytes"] = sh(["sysctl", "-n", "hw.memsize"])
        m["model"] = sh(["sysctl", "-n", "hw.model"])
        m["os"] = sh(["sw_vers"]).replace("\n", "; ").replace("\t", " ")
    else:
        m["cpu_model"] = platform.processor()
    runner = {k: os.environ[k] for k in ("RUNNER_OS", "RUNNER_ARCH", "RUNNER_NAME", "ImageOS", "ImageVersion",
                                         "RUNNER_ENVIRONMENT") if os.environ.get(k)}
    if runner:
        m["github_runner"] = runner
    return m


def provenance(tree: Path) -> dict:
    if (tree / ".git").exists():
        p = {"commit": sh(["git", "rev-parse", "HEAD"], cwd=tree),
             "describe": sh(["git", "log", "-1", "--format=%h %cI %s"], cwd=tree)[:300]}
    else:
        p = {"commit": None, "note": "not a git checkout (see context, when given)"}
    gh = {k: os.environ[k] for k in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_REF_NAME", "GITHUB_RUN_ID",
                                     "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME", "GITHUB_WORKFLOW") if os.environ.get(k)}
    if gh:
        p["github"] = gh
        if gh.get("GITHUB_REPOSITORY") and gh.get("GITHUB_RUN_ID"):
            p["run_url"] = "https://github.com/%s/actions/runs/%s" % (gh["GITHUB_REPOSITORY"], gh["GITHUB_RUN_ID"])
    return p


# ---------------------------------------------------------------------------------------------------- the run

def build_engine(tree: Path, work: Path, env: dict, record: dict, log):
    """`cargo fetch`, then one timed `cargo build --release --offline --bin antza` (dependencies included: on a fresh
    runner the target folder is empty). Returns the binary's path."""
    crates = tree / "crates"
    cargo = shutil.which("cargo", path=env["PATH"]) or "cargo"
    fetch = subprocess.run([cargo, "fetch"], cwd=crates, env=env, capture_output=True, text=True)
    r = timed([cargo, "build", "--release", "--offline", "--bin", "antza"], crates, env, work, top=False)
    record["engine_build"] = {"how": "one build after `cargo fetch`: the whole release build of the engine with its "
                                     "dependencies, from an empty target folder when the runner is fresh",
                              "fetch_exit": fetch.returncode, "run": r}
    log("engine build: wall %s s, cpu %s s, exit %s" % (r.get("wall_s"), r.get("cpu_s"), r.get("exit")))
    if r.get("exit") != 0:
        record["failures"].append({"where": "engine build", "exit": r.get("exit"), "stderr_tail": r.get("stderr_tail")})
        return None
    meta = json.loads(subprocess.run([cargo, "metadata", "--format-version", "1", "--no-deps"], cwd=crates, env=env,
                                     capture_output=True, text=True, check=True).stdout)
    return Path(meta["target_directory"]) / "release" / ("antza.exe" if os.name == "nt" else "antza")


def run(a) -> int:
    tree = Path(a.tree).resolve()
    tiny = a.subset == "tiny"
    reps = a.reps or (2 if tiny else REPS)
    lean_reps = a.lean_reps if a.lean_reps is not None else (1 if tiny else LEAN_REPS)
    version = a.version or workspace_version(tree)
    out_dir = Path(a.out_dir).resolve()
    out = Path(a.out).resolve() if a.out else out_dir / ("timings-%s%s.json" % (version, ("-" + a.label) if a.label else ""))
    work = Path(a.work).resolve() if a.work else out.parent / ("timings-work-" + version)
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    inputs = dict(kv.split("=", 1) for kv in a.input_dir)
    if a.nice:
        os.nice(a.nice)
    env = dict(os.environ)
    if a.path_prepend:
        env["PATH"] = os.pathsep.join(a.path_prepend + [env.get("PATH", "")])
    record = {"format": FORMAT, "version": version, "label": a.label, "subset": a.subset or "all",
              "started": now(), "ended": None, "outcome": "running", "note": a.note,
              "how": {"order": "one command at a time, sequentially",
                      "repeats": reps, "lean_repeats": lean_reps,
                      "warmup": "each engine and checker command runs once more first (rep 0, warmup true): "
                                "recorded, left out of the summaries (a cold file cache)",
                      "wall": "time.perf_counter around the command",
                      "cpu": "user + sys of the command's whole process tree: the RUSAGE_CHILDREN difference across "
                             "the command (every descendant it waited for)",
                      "memory": "maxrss_bytes: the peak resident set of the command's own process (wait4), in bytes; "
                                "for `lake build` that is lake's own process, not the lean processes it starts",
                      "summary": "over the successful non-warm-up runs: median, min, max and spread (max - min) of "
                                 "wall and CPU time; median and max of the peak memory",
                      "load": "1-minute load average before and after each run; the %d busiest other processes by "
                              "ps's %%CPU before each run (top_before)" % TOP,
                      "nice": ("every command at nice %d (inherited from the driver)" % a.nice) if a.nice
                              else "not used: normal priority",
                      "lean": "clean copies of lean/ (no .lake): the whole default build (`lake build`, parallel), "
                              "then `lake build <module>` one module at a time in import order and `lake build "
                              "antzalean`, then a no-op build of the first module (lake's own overhead)",
                      "engine_output": "the engine's output to a scratch file; output_equals_shipped_input says whether "
                                       "it is byte for byte the shipped input the checker reads"},
              "machine": machine(), "provenance": provenance(tree), "binaries": {}, "inputs": inputs,
              "lean": {}, "families": [], "failures": []}
    if a.extra:
        record["context"] = json.loads(Path(a.extra).read_text())
    out.parent.mkdir(parents=True, exist_ok=True)

    def flush():
        tmp = out.with_name(out.name + ".partial")
        tmp.write_text(json.dumps(record, indent=1) + "\n")
        os.replace(tmp, out)

    def log(msg):
        print(now(), msg, flush=True)

    flush()
    try:
        record["toolchains"] = {"rustc": sh(["rustc", "--version"], env=env), "cargo": sh(["cargo", "--version"], env=env)}
        engine = a.antza
        if a.build_engine:
            engine = build_engine(tree, work, env, record, log)
        if engine:
            engine = str(Path(engine).resolve())
            record["binaries"]["antza"] = {"path": engine, "sha256": sha256(engine),
                                           "version": sh([engine, "version"], env=env)[:300]}
        if lean_reps > 0:
            measure_lean(tree, work, env, lean_reps, tiny, record, log)
            flush()
        checker = a.antzalean or (str(work / "bin/antzalean") if (work / "bin/antzalean").exists() else None)
        if not checker:
            raise RuntimeError("no checker: give --antzalean or let the Lean build make it (not in --subset tiny)")
        checker = str(Path(checker).resolve())
        record["binaries"]["antzalean"] = {"path": checker, "sha256": sha256(checker),
                                           "built_here": not a.antzalean}
        fams = FAMILIES + deposit_families(tree)
        if tiny:
            fams = [f for f in FAMILIES if f[0] in TINY] + deposit_families(tree, tiny=True)
        if a.only:
            keep = set(a.only.split(","))
            fams = [f for f in fams if f[0] in keep]
        measure_families(tree, work, checker, engine, env, reps, fams, inputs, record, log, flush)
    except Exception as e:
        import traceback
        record["failures"].append({"where": "driver", "error": repr(e), "traceback": traceback.format_exc()[-2000:]})
    record["table"] = table(record)
    record["ended"] = now()
    record["outcome"] = "measured" if not record["failures"] else "measured with %d failures" % len(record["failures"])
    flush()
    if not a.keep_work:
        shutil.rmtree(work, ignore_errors=True)
    log("%s -> %s" % (record["outcome"], out))
    return 0 if not record["failures"] else 1


def parser():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="measure and write the record")
    r.add_argument("--tree", default=".", help="the repository's root (lean/, data/, crates/)")
    r.add_argument("--antza", help="the engine binary (else --build-engine, else no engine timings)")
    r.add_argument("--build-engine", action="store_true", help="cargo build --release the engine, timed once")
    r.add_argument("--antzalean", help="the checker binary (default: the one the Lean build makes)")
    r.add_argument("--out-dir", default=".", help="the record goes here as timings-<version>[-<label>].json")
    r.add_argument("--out", help="the record's path, instead of --out-dir's name")
    r.add_argument("--label", default="", help="appended to the record's name (e.g. macos)")
    r.add_argument("--version", help="default: crates/Cargo.toml's workspace version")
    r.add_argument("--work", help="scratch folder (default: beside the record); emptied first, removed after")
    r.add_argument("--reps", type=int, default=0, help="repetitions per command after the warm-up (default %d)" % REPS)
    r.add_argument("--lean-reps", type=int, default=None, help="clean Lean builds (default %d; 0: none)" % LEAN_REPS)
    r.add_argument("--subset", choices=["tiny"], help="tiny: one Lean module, two families, one deposit batch of two")
    r.add_argument("--only", help="comma-separated family ids")
    r.add_argument("--input-dir", action="append", default=[], metavar="NAME=PATH",
                   help="a folder named in the families (course=PATH: the course's mode files)")
    r.add_argument("--nice", type=int, default=0, help="run at this nice level (children inherit it)")
    r.add_argument("--path-prepend", action="append", default=[], help="folders put first on PATH (e.g. ~/.elan/bin)")
    r.add_argument("--extra", help="a JSON file whose content is kept in the record as `context`")
    r.add_argument("--note")
    r.add_argument("--keep-work", action="store_true")
    v = sub.add_parser("version", help="print the workspace version")
    v.add_argument("--tree", default=".")
    return ap


def main(argv=None) -> int:
    a = parser().parse_args(argv)
    if a.cmd == "version":
        print(workspace_version(Path(a.tree)))
        return 0
    return run(a)


if __name__ == "__main__":
    sys.exit(main())
