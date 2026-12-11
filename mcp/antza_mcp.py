#!/usr/bin/env python3
"""Antza's MCP server (R10, N58): the engine's questions as tools for a language model, over stdio (JSON-RPC 2.0, the
Model Context Protocol: initialize, tools/list, tools/call). The model asks and the engine computes (drs:L139's rule):
each tool runs one `antza` command, or reads one file the engine wrote, and returns the card unchanged with the
command that made it, so that every number in an answer can be traced to a call. Every call is appended to the call
log (`ANTZA_MCP_LOG`, default mcp/calls.jsonl beside this file: the tool, its arguments, the command, the card's
SHA-256 and its text), which the audit of R10 reads. Nothing here computes.

Run:  python3 mcp/antza_mcp.py            (a client starts it and speaks on its standard input and output)
Standard library only; the engine's command is found as the project's tools find it (ecosystem/tools/paths.py).
"""
import hashlib
import json
import os
import sqlite3
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0, str(PROJECT / "ecosystem" / "tools"))
from paths import antza  # noqa: E402

LOG = Path(os.environ.get("ANTZA_MCP_LOG", HERE / "calls.jsonl"))
PROTOCOL = "2025-06-18"

TOOLS = [
    {"name": "find_symmetry", "description": "The space group of a structure (a CIF file) within a tolerance in Å: type, symbols, operators and the verified deviation (antza find TOL FILE).",
     "inputSchema": {"type": "object", "properties": {"file": {"type": "string", "description": "Path of a CIF file"}, "tolerance": {"type": "number", "description": "Tolerance in Å (default 0.001)"}}, "required": ["file"]}},
    {"name": "supergroups", "description": "PSEUDO's question: the minimal supergroups a structure nearly has within a metric strain, with each one's largest and mean atomic displacement (antza supergroups-of STRAIN FILE K).",
     "inputSchema": {"type": "object", "properties": {"file": {"type": "string"}, "strain": {"type": "number", "description": "Largest relative metric strain (default 0.02)"}, "k": {"type": "integer", "description": "Largest k-index (default 4)"}}, "required": ["file"]}},
    {"name": "chain", "description": "The pseudosymmetry chain upwards from a structure: each consistent minimal supergroup within the largest displacement, searched again from its averaged structure (antza chain STRAIN DISP FILE DEPTH).",
     "inputSchema": {"type": "object", "properties": {"file": {"type": "string"}, "strain": {"type": "number"}, "displacement": {"type": "number", "description": "Largest step in Å (default 1.0)"}, "depth": {"type": "integer", "description": "Default 4"}}, "required": ["file"]}},
    {"name": "loop", "description": "From a distorted structure alone: its parent (the highest symmetry the chain reaches, or a type given), the transformation (P, p), the symmetry modes with labels and amplitudes, the tilts of a double perovskite and the domain states (antza loop FILE TARGET STRAIN).",
     "inputSchema": {"type": "object", "properties": {"file": {"type": "string"}, "target": {"type": "integer", "description": "Space-group type of the parent (default: the highest reached)"}, "strain": {"type": "number"}, "parent": {"type": "string", "description": "A published parent (CIF) decomposed beside the loop's"}}, "required": ["file"]}},
    {"name": "modes", "description": "The symmetry-mode decomposition of a distorted structure against a given parent and basis: irreps with labels, modes and amplitudes in Å (antza modes PARENT DISTORTED BASIS ox oy oz).",
     "inputSchema": {"type": "object", "properties": {"parent": {"type": "string"}, "distorted": {"type": "string"}, "basis": {"type": "string", "description": "The distorted cell in the parent's, e.g. 1/2a+1/2b,-1/2a+1/2b,c"}, "origin": {"type": "array", "items": {"type": "number"}, "description": "Origin shift (default 0,0,0)"}}, "required": ["parent", "distorted", "basis"]}},
    {"name": "explain", "description": "The engine's glossary: the definition of a term the cards use (operator, index, t-subgroup, …), with its source; without a term, every entry (antza glossary).",
     "inputSchema": {"type": "object", "properties": {"term": {"type": "string"}}}},
    {"name": "scan_query", "description": "A read-only SQL SELECT over the scan's database (data/scan/local.sqlite: tables structures, steps, runs), as the scan wrote it.",
     "inputSchema": {"type": "object", "properties": {"sql": {"type": "string", "description": "One SELECT statement"}}, "required": ["sql"]}},
]


def run(args, timeout=1800):
    p = subprocess.run([str(antza()), *args], capture_output=True, text=True, timeout=timeout, cwd=PROJECT)
    if p.returncode != 0:
        raise RuntimeError(p.stderr.strip() or f"antza {' '.join(args)} failed")
    return p.stdout


def num(v, default):
    return str(default if v is None else v)


def call(name, a):
    """The tool's command and its card, unchanged."""
    if name == "find_symmetry":
        args = ["find", num(a.get("tolerance"), 0.001), a["file"]]
        return args, run(args)
    if name == "supergroups":
        args = ["supergroups-of", num(a.get("strain"), 0.02), a["file"], num(a.get("k"), 4)]
        return args, run(args)
    if name == "chain":
        args = ["chain", num(a.get("strain"), 0.02), num(a.get("displacement"), 1.0), a["file"], num(a.get("depth"), 4)]
        return args, run(args)
    if name == "loop":
        args = ["loop", a["file"], num(a.get("target"), "-"), num(a.get("strain"), 0.02)]
        if a.get("parent"):
            args += ["--parent", a["parent"]]
        return args, run(args)
    if name == "modes":
        o = a.get("origin") or [0, 0, 0]
        args = ["modes", a["parent"], a["distorted"], a["basis"], *[str(x) for x in o]]
        return args, run(args)
    if name == "explain":
        card = run(["glossary"])
        if a.get("term"):
            entries = [e for e in json.loads(card)["entries"] if e["term"].lower() == a["term"].lower()]
            card = json.dumps({"entries": entries}, ensure_ascii=False)
        return ["glossary"], card
    if name == "scan_query":
        sql = a["sql"].strip().rstrip(";")
        if not sql.lower().startswith("select") or ";" in sql:
            raise RuntimeError("only one SELECT statement is allowed")
        db = sqlite3.connect(f"file:{PROJECT / 'data/scan/local.sqlite'}?mode=ro", uri=True)
        cur = db.execute(sql)
        cols = [c[0] for c in cur.description]
        rows = [dict(zip(cols, r)) for r in cur.fetchmany(500)]
        return ["sqlite3 data/scan/local.sqlite", sql], json.dumps({"columns": cols, "rows": rows, "truncated_at": 500}, ensure_ascii=False)
    raise RuntimeError(f"no tool called {name}")


def log(entry):
    LOG.parent.mkdir(parents=True, exist_ok=True)
    with LOG.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")


def handle(msg):
    method, mid, params = msg.get("method"), msg.get("id"), msg.get("params") or {}
    if method == "initialize":
        return {"jsonrpc": "2.0", "id": mid, "result": {"protocolVersion": params.get("protocolVersion", PROTOCOL), "capabilities": {"tools": {}},
                "serverInfo": {"name": "antza", "version": run(["version"]).strip()},
                "instructions": "Antza computes; you ask. Every number in your answer must come from a tool's card, quoted as the card writes it."}}
    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": mid, "result": {"tools": TOOLS}}
    if method == "tools/call":
        name, a = params.get("name"), params.get("arguments") or {}
        t0 = time.time()
        try:
            args, card = call(name, a)
            log({"time": time.strftime("%Y-%m-%dT%H:%M:%S"), "tool": name, "arguments": a, "command": "antza " + " ".join(args) if args[0] != "sqlite3 data/scan/local.sqlite" else " ".join(args),
                 "sha256": hashlib.sha256(card.encode()).hexdigest(), "seconds": round(time.time() - t0, 3), "card": card})
            return {"jsonrpc": "2.0", "id": mid, "result": {"content": [{"type": "text", "text": card}], "isError": False}}
        except Exception as e:  # the engine's own words go back to the model
            log({"time": time.strftime("%Y-%m-%dT%H:%M:%S"), "tool": name, "arguments": a, "error": str(e)})
            return {"jsonrpc": "2.0", "id": mid, "result": {"content": [{"type": "text", "text": str(e)}], "isError": True}}
    if method == "ping":
        return {"jsonrpc": "2.0", "id": mid, "result": {}}
    if mid is None:   # a notification (notifications/initialized, …): no answer
        return None
    return {"jsonrpc": "2.0", "id": mid, "error": {"code": -32601, "message": f"no method {method}"}}


def main():
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            out = handle(json.loads(line))
        except Exception as e:
            out = {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": str(e)}}
        if out is not None:
            sys.stdout.write(json.dumps(out, ensure_ascii=False) + "\n")
            sys.stdout.flush()


if __name__ == "__main__":
    main()
