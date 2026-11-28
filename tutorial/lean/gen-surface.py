#!/usr/bin/env python3
"""Run Surface.lean through `lean --json` (Init only) and write ../web/surface.json:
a list of {name, comment, source, outputs[]} blocks, one per `-- @example`."""
import json, os, subprocess
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, "Surface.lean")).read().split("\n")
blocks, cur = [], None
for i, line in enumerate(src, 1):
    if line.startswith("-- @example "):
        cur = {"name": line[12:].strip(), "start": i, "comment": [], "source": [], "outputs": []}
        blocks.append(cur)
    elif cur is not None:
        if line.startswith("-- ") and not cur["source"]:
            cur["comment"].append(line[3:])
        else:
            cur["source"].append(line)
out = subprocess.run(["lean", "--json", "Surface.lean"], cwd=here, capture_output=True, text=True).stdout
for msg in map(json.loads, filter(None, out.split("\n"))):
    line = msg["pos"]["line"]
    owner = [b for b in blocks if b["start"] <= line][-1]
    owner["outputs"].append({"line": line, "severity": msg["severity"], "text": msg["data"]})
for b in blocks:
    b["comment"] = " ".join(b["comment"])
    b["source"] = "\n".join(b["source"]).strip()
    del b["start"]
json.dump(blocks, open(os.path.join(here, "..", "web", "surface.json"), "w"), indent=1, ensure_ascii=False)
print(f"wrote {len(blocks)} examples")
