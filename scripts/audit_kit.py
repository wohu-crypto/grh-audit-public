#!/usr/bin/env python3
"""Compact, self-contained reproduction of the core counts in this audit.

Usage:
    python3 audit_kit.py [SRC]

SRC defaults to the compact GRH development:
    grh-compact/src

Definitions (stated so that they can be checked):
  * file      : a *.lean file under SRC
  * line      : a physical line (wc -l)
  * decl      : a line beginning with `theorem` or `lemma`, optionally preceded by
                an attribute `@[...]`, `private`, `protected`, `noncomputable`
  * closure   : the set of SRC files reachable from New/Main.lean by `import`
                edges resolved inside SRC (Mathlib imports are external)
  * zero-decl : a declaration whose header (from its first line to the first
                `:= by`, `where`, or blank line) contains `entireL` or `LFunction`
                together with `= 0` or `zero`
"""
import os, re, sys, json

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("GRH_SRC", "")
if not ROOT:
    sys.exit("usage: python3 scripts/audit_kit.py <path-to-grh-compact/src>  (or set GRH_SRC)")

def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)

def module_of(path: str) -> str:
    rel = os.path.relpath(path, ROOT)
    return rel[:-5].replace(os.sep, ".")

files = []
for dp, _, fs in os.walk(ROOT):
    for f in fs:
        if f.endswith(".lean"):
            files.append(os.path.join(dp, f))
files.sort()
texts = {}
for p in files:
    with open(p, encoding="utf-8", errors="replace") as fh:
        texts[p] = fh.read()

mods = {module_of(p): p for p in files}
imports = {}
for p in files:
    imps = []
    for m in re.finditer(r"^\s*import\s+([\w.]+)", strip_comments(texts[p]), re.M):
        if m.group(1) in mods:
            imps.append(mods[m.group(1)])
    imports[p] = imps

# --- counts
lines = sum(t.count("\n") + (0 if t.endswith("\n") else 1) for t in texts.values())
decl_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma)\s+([A-Za-z_][\w'.]*)", re.M)
decls = []
for p in files:
    for m in decl_re.finditer(strip_comments(texts[p])):
        decls.append((p, m.group(2)))

# --- closure
start = mods.get("New.Main")
seen, stack = set(), [start] if start else []
while stack:
    p = stack.pop()
    if p in seen:
        continue
    seen.add(p)
    stack.extend(imports[p])

# --- zero-decl approximation
def header(block: str) -> str:
    for stop in ("\n:= by", "\nwhere", "\n\n"):
        i = block.find(stop)
        if i >= 0:
            block = block[:i]
    return block

zero_decls = []
for p in files:
    body = strip_comments(texts[p])
    for m in re.finditer(r"^\s*(?:theorem|lemma)\s+([A-Za-z_][\w'.]*)", body, re.M):
        start_i = m.start()
        end_i = body.find("\n\n", start_i)
        blk = body[start_i:end_i if end_i > 0 else len(body)]
        h = header(blk)
        if ("entireL" in h or "LFunction" in h) and ("= 0" in h or "zero" in h):
            zero_decls.append((p, m.group(1)))

z_names = ["zero_density_quadTwist", "exists_entireL_quadTwist_ne_zero",
           "entireL_ne_zero_of_primeError_le", "New.grh"]
present = {n: any(n == d for _, d in decls) for n in z_names}
in_closure = {n: any(n == d and p in seen for p, d in decls) for n in z_names}

out = {
    "root": ROOT,
    "files": len(files),
    "lines": lines,
    "decls": len(decls),
    "closure_files": len(seen),
    "closure_decls": sum(1 for p, _ in decls if p in seen),
    "zero_decls_total": len(zero_decls),
    "zero_decls_in_closure": sum(1 for p, _ in zero_decls if p in seen),
    "z_names_present": present,
    "z_names_in_closure": in_closure,
}
print(json.dumps(out, indent=2, ensure_ascii=False))
