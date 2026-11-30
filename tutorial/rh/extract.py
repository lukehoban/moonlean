#!/usr/bin/env python3
"""Cuts the dependency closure of some constants out of a lean4export NDJSON export.

    zstd -dc challenge.ndjson.zst | extract.py [--proofs] ROOT... > closure.ndjson

The closure holds every declaration that the roots' types mention, and, for definitions,
their values, transitively. Theorem values (proofs) are followed only with --proofs. Without
it, a theorem is written as an axiom of the same type, and its name is listed in the meta
line's "meta.moonlean.trusted", so tools can tell these apart from real axioms.

Lines keep their order and ids, since MoonLean's parser accepts sparse ids. The input is read
twice: once to index it, and once to write the closure.
"""
import array, json, sys, tempfile, shutil

# Constants the kernel reaches for itself (literals and Nat acceleration).
KERNEL_EXTRAS = [
    "Nat", "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "Nat.pow",
    "Nat.log2", "String", "String.ofList", "Char.ofNat", "Eq", "Bool",
]
DECL_KINDS = (b'{"def"', b'{"thm"', b'{"axiom"', b'{"opaque"', b'{"quot"', b'{"inductive"')


def decl_info(k, v):
    """(constants declared, name ids mentioned, type roots, value roots, is theorem)"""
    if k == "inductive":
        parts = v["types"] + v["ctors"] + v["recs"]
        consts = [x["name"] for x in parts]
        nm = set()
        for x in parts:
            nm.update(x.get("levelParams", []), x.get("all", []), x.get("ctors", []))
            nm.update(r["ctor"] for r in x.get("rules", []))
            if "induct" in x:
                nm.add(x["induct"])
        ty = [x["type"] for x in parts] + [r["rhs"] for x in v["recs"] for r in x["rules"]]
        return consts, nm | set(consts), ty, [], False
    nm = set(v.get("levelParams", [])) | set(v.get("all", [])) | {v["name"]}
    val = [v["value"]] if "value" in v else []
    return [v["name"]], nm, [v["type"]], val, k == "thm"


def main():
    args = sys.argv[1:]
    proofs = "--proofs" in args
    roots = [a for a in args if not a.startswith("--")]
    src = sys.stdin.buffer
    if not src.seekable():
        tmp = tempfile.TemporaryFile()
        shutil.copyfileobj(src, tmp, 1 << 24)
        tmp.seek(0)
        src = tmp

    names = {}  # name id -> (prefix id, component)
    kids = [array.array("i") for _ in range(3)]  # child expressions
    econst = array.array("i")  # name id of a const expression, else -1
    ename = array.array("i")  # binder or projection type name id, else -1
    decls = []  # (byte offset, constants, mentioned names, type roots, value roots, theorem)
    by_name = {}  # constant name id -> decl index
    level_names = set()

    off = 0
    for line in src:
        if line.startswith(b'{"in"'):
            j = json.loads(line)
            v = j.get("str") or j.get("num")
            names[j["in"]] = (v["pre"], v["str"] if "str" in v else v["i"])
        elif line.startswith(b'{"il"'):
            j = json.loads(line)
            if "param" in j:
                level_names.add(j["param"])
        elif line.startswith(DECL_KINDS):
            (k, v), = json.loads(line).items()
            info = decl_info(k, v)
            for c in info[0]:
                by_name[c] = len(decls)
            decls.append((off,) + info)
        elif not line.startswith(b'{"meta"'):
            j = json.loads(line)
            i = j.pop("ie")
            (k, v), = j.items()
            while len(econst) <= i:
                for a in kids:
                    a.append(-1)
                econst.append(-1)
                ename.append(-1)
            ks = ()
            if k == "const":
                econst[i] = v["name"]
            elif k == "app":
                ks = (v["fn"], v["arg"])
            elif k in ("lam", "forallE"):
                ks = (v["type"], v["body"])
                ename[i] = v["name"]
            elif k == "letE":
                ks = (v["type"], v["value"], v["body"])
                ename[i] = v["name"]
            elif k == "proj":
                ks = (v["struct"],)
                ename[i] = v["typeName"]
            elif k == "mdata":
                ks = (v["expr"],)
            for s, c in enumerate(ks):
                kids[s][i] = c
        off += len(line)

    def name_str(i):
        parts = []
        while i:
            pre, s = names[i]
            parts.append(str(s))
            i = pre
        return ".".join(reversed(parts))

    ids = {name_str(i): i for i in names}
    want = []
    for r in roots + KERNEL_EXTRAS:
        if r in ids and ids[r] in by_name:
            want.append(by_name[ids[r]])
        elif r in roots:
            sys.exit(f"extract: no declaration {r}")

    keep, trusted = set(), set()
    seen = bytearray(len(econst))
    stack = []
    while want:
        d = want.pop()
        if d in keep:
            continue
        keep.add(d)
        _, _, _, ty, val, thm = decls[d]
        stack.extend(ty)
        if thm and not proofs:
            trusted.add(d)
        else:
            stack.extend(val)
        while stack:
            e = stack.pop()
            if seen[e]:
                continue
            seen[e] = 1
            c = econst[e]
            if c >= 0:
                if by_name[c] not in keep:
                    want.append(by_name[c])
                continue
            for a in kids:
                if a[e] >= 0 and not seen[a[e]]:
                    stack.append(a[e])

    keep_names = set(level_names)
    for e in range(len(econst)):
        if seen[e]:
            if econst[e] >= 0:
                keep_names.add(econst[e])
            if ename[e] >= 0:
                keep_names.add(ename[e])
    for d in keep:
        keep_names.update(decls[d][2])
    for n in list(keep_names):
        while n in names and n not in (0,):
            n = names[n][0]
            keep_names.add(n)
    at = {decls[d][0]: d for d in keep}
    trusted_names = sorted(name_str(decls[d][1][0]) for d in trusted)

    out = sys.stdout.buffer
    written = 0
    src.seek(0)
    off = 0
    for line in src:
        n = len(line)
        keep_line = False
        if line.startswith(b'{"in"'):
            keep_line = json.loads(line)["in"] in keep_names
        elif line.startswith(b'{"il"'):
            keep_line = True
        elif line.startswith(b'{"meta"'):
            j = json.loads(line)
            j["meta"]["moonlean"] = {"roots": roots, "trusted": trusted_names}
            line = (json.dumps(j, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
            keep_line = True
        elif line.startswith(DECL_KINDS):
            if off in at:
                keep_line = True
                if at[off] in trusted:
                    (_, v), = json.loads(line).items()
                    ax = {"axiom": {"isUnsafe": False, "levelParams": v["levelParams"],
                                    "name": v["name"], "type": v["type"]}}
                    line = (json.dumps(ax, separators=(",", ":")) + "\n").encode()
        else:
            i = json.loads(line)["ie"]
            keep_line = i < len(seen) and seen[i]
        if keep_line:
            out.write(line)
            written += len(line)
        off += n
    print(f"extract: {len(keep)} of {len(decls)} declarations ({len(trusted)} theorems without "
          f"proofs), {written:,} bytes", file=sys.stderr)


if __name__ == "__main__":
    main()
