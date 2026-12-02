#!/usr/bin/env python3
"""v3.0 pruning plan: which k2 modules become dead once ChenRay covers log N >= 200.

Run from k2/:  python3 scripts/v3_prune_plan.py [--write-lists DIR]

Model:
* "pure" seeds: modules that mention chunk15..chunk18 (`chunk1[5-8]` / `Chunk1[5-8]`) and none
  of chunk01..chunk14. They are deleted.
* "edit" set: modules that mention both. They must be trimmed to chunks 01..14, and their imports
  of deleted modules are dropped.
* Propagation: a module is deleted when every module importing it is deleted, or is an edit-set
  module (whose import of it is dropped). Modules that the kept roots import through a non-dead path
  survive automatically.
* Protected: roots, ChenRay/**, Coarse* (still needed on [3684, 57600]), TailPureGRH/** (still
  needed above 10^25000).
Output: the deletion list, the edit list, and per-family counts.
"""
import os, re, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
mods = {}
for d in ["BuchstabSwitchingK2", "ChenRay"]:
    for dp, _, fs in os.walk(d):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                mods[p[:-5].replace("/", ".")] = p
for f in ["BuchstabSwitchingK2.lean", "ChenRay.lean", "AxiomsCheckK2.lean", "Challenge.lean"]:
    if os.path.exists(f):
        mods[f[:-5]] = f
imports = {m: re.findall(r"^import (\S+)", open(p).read(), re.M) for m, p in mods.items()}
importers = collections.defaultdict(set)
for m, ims in imports.items():
    for i in ims:
        importers[i].add(m)

HI = re.compile(r"\b[cC]hunk1[5-8]\b|\bchunk1[5-8]_|\bChunk1[5-8]Internal\b|\bordCh1[5-8]")
LO = re.compile(r"\b[cC]hunk(0[1-9]|1[0-4])\b|\bchunk(0[1-9]|1[0-4])_|\bordCh(0[1-9]|1[0-4])")
pure, edit = set(), set()
for m, p in mods.items():
    if not m.startswith("BuchstabSwitchingK2"):
        continue
    t = open(p).read()
    if HI.search(t):
        (edit if LO.search(t) else pure).add(m)
# the four chunk certificate modules themselves
for k in range(15, 19):
    pure.add(f"BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk{k}")

def protected(m):
    return (m in ("BuchstabSwitchingK2", "ChenRay", "AxiomsCheckK2", "Challenge")
            or m.startswith("ChenRay.") or ".TailPureGRH." in m
            or re.search(r"\.Coarse[A-Za-z0-9]*$", m) or ".Certs.Coarse" in m)

dead = set(pure)
changed = True
while changed:
    changed = False
    for m in mods:
        if m in dead or protected(m) or m in edit:
            continue
        imp = importers.get(m, set())
        # dead iff it has importers and all of them are dead (edit-set importers keep it alive:
        # conservative, since we cannot tell from the graph which half of the edit file uses it)
        if imp and all(i in dead for i in imp):
            dead.add(m); changed = True

# also: modules imported by edit-set files only, that themselves are pure seeds, are in `dead`
fam = collections.Counter(re.sub(r"[_0-9]+[A-Za-z0-9_]*$", "", m.split(".")[-1]) for m in dead)
print(f"dead modules: {len(dead)}")
for k, v in sorted(fam.items(), key=lambda kv: -kv[1]):
    print(f"  {v:5d}  {k}")
print(f"edit-set (trim to chunks 01..14): {len(edit)}")
for m in sorted(edit):
    print("  ", mods[m])
if "--write-lists" in sys.argv:
    d = sys.argv[sys.argv.index("--write-lists") + 1]
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, "v3_delete.txt"), "w").write("".join(mods[m] + "\n" for m in sorted(dead)))
    open(os.path.join(d, "v3_edit.txt"), "w").write("".join(mods[m] + "\n" for m in sorted(edit)))
