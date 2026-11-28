#!/usr/bin/env python3
"""Measure proof sizes of the evaluation-form prover experiment.

For each root theorem, `Closure.lean` computes the transitive closure of
repo-local (`SumcheckProtocol.*`) declarations it depends on (types and
values, via the Lean environment). This script counts nonblank, noncomment
source lines of every declaration in that closure (its source range, plus an
immediately preceding `omit ... in` line), and groups them by category.

Counting rule: block comments `/- ... -/` (nested, including docstrings
`/--`, `/-!`) and line comments `--` are removed; remaining nonblank lines
are counted. Lines outside declarations (imports, `namespace`, `variable`,
`section`, `open`) are not counted, for either route.

Usage (from the repo root, after `lake build SumcheckProtocol`):

    python3 scripts/proof_size/measure.py
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

NS = "SumcheckProtocol.EvalRef."
MP = "SumcheckProtocol.MultilinearProver."
ROUTES = {
    "baseline: multi_round_correctness": [MP + "multi_round_correctness"],
    "new: multi_round_correctness_viaRef": [NS + "multi_round_correctness_viaRef"],
    "new: LinearTime = ref": [NS + "multilinearProverEvalForm_eq_refTranscript"],
    "new: symbolic bridge": [NS + "refMessage_toEvalTable"],
    "new: LogSpace = ref": [NS + "logSpaceProver_eq_refTranscript"],
    "new: LogSpace symbolic": [NS + "logSpaceProver_correct"],
    "new: Blendy = ref": [NS + "blendyProver_eq_refTranscript"],
    "new: Blendy symbolic": [NS + "blendyProver_correct"],
}

SUBST_GROUP = {
    "substRound0_preserves_multilinear", "SubstRound0PreservesMultilinear",
    "fromCMvPolynomial_substRound0_symm", "fromCMvPolynomial_substRound0",
    "degreeOf_polynomial_eval_C_le_sup",
}
LINEAR_ALGO = {"computeS0S1_msb", "fold_msb_succ", "multilinearProverEvalForm"}


def category(name: str, module: str) -> str:
    short = name.split(".")[-1]
    m = module.replace("SumcheckProtocol.", "")
    if m == "Src.MultilinearProver":
        return "impl: LinearTimeSC" if short in LINEAR_ALGO else "pre-existing spec/infra"
    if m == "Src.LogSpaceProver":
        return "impl: LogSpaceSC"
    if m == "Src.BlendyProver":
        return "impl: BlendySC"
    if m == "Src.LagrangeStream":
        return "impl: shared streaming (loopSum, lagSum)"
    if m == "Src.EvalRef":
        return "new: eval-form reference spec"
    if m == "Properties.EvalRef.Basic":
        return "new: shared eval-form math"
    if m == "Properties.EvalRef.Streaming":
        return "new: shared streaming proofs"
    if m == "Properties.EvalRef.SymbolicBridge":
        return "new: shared symbolic bridge"
    if m == "Properties.EvalRef.LinearTime":
        return "new: LinearTimeSC-specific proof"
    if m == "Properties.EvalRef.LogSpace":
        return "new: LogSpaceSC-specific proof"
    if m == "Properties.EvalRef.Blendy":
        return "new: BlendySC-specific proof"
    if m == "Src.SubstRound0" or short in SUBST_GROUP:
        return "pre-existing substRound0 lemmas"
    if m in ("Properties.MultilinearProver", "Properties.MultilinearProverBridge",
             "Properties.Lemmas.Hypercube"):
        return "baseline proof"
    return "pre-existing spec/infra"


def strip_comments(text: str) -> str:
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if text[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


_file_cache = {}


def file_lines(module: str):
    if module not in _file_cache:
        path = os.path.join(ROOT, *module.split(".")) + ".lean"
        with open(path, encoding="utf-8") as fh:
            raw = fh.read().split("\n")
        stripped = strip_comments("\n".join(raw)).split("\n")
        _file_cache[module] = (raw, stripped)
    return _file_cache[module]


def decl_loc(module: str, start: int, end: int) -> int:
    raw, stripped = file_lines(module)
    s = start
    # include a preceding `omit [...] in` line
    if s >= 2 and re.match(r"^\s*omit\b.*\bin\s*$", raw[s - 2]):
        s -= 1
    return sum(1 for ln in stripped[s - 1:end] if ln.strip())


def closure(roots):
    env = dict(os.environ, ROOTS=",".join(roots))
    res = subprocess.run(["lake", "env", "lean", "scripts/proof_size/Closure.lean"],
                         cwd=ROOT, env=env, capture_output=True, text=True, check=True)
    decls = {}
    for line in res.stdout.splitlines():
        if line.startswith("DECL "):
            _, name, module, a, b = line.split()
            decls[name] = (module, int(a), int(b))
    if not decls:
        sys.exit("empty closure:\n" + res.stdout + res.stderr)
    return decls


def summarize(decls):
    cats = {}
    for name, (module, a, b) in decls.items():
        c = category(name, module)
        cats.setdefault(c, [0, 0])
        cats[c][0] += 1
        cats[c][1] += decl_loc(module, a, b)
    return cats


def loc_of(decls):
    return sum(decl_loc(m, a, b) for (m, a, b) in decls.values())


def table(title, decls):
    cats = summarize(decls)
    print(f"\n### {title}\n")
    print("| category | decls | LOC |")
    print("|---|---:|---:|")
    for c in sorted(cats):
        print(f"| {c} | {cats[c][0]} | {cats[c][1]} |")
    print(f"| **total** | {sum(v[0] for v in cats.values())} | {sum(v[1] for v in cats.values())} |")


def main():
    closures = {k: closure(v) for k, v in ROUTES.items()}
    for k, d in closures.items():
        table(k, d)

    base = closures["baseline: multi_round_correctness"]
    new = closures["new: multi_round_correctness_viaRef"]
    common = set(base) & set(new)
    print("\n### Milestone 1: same theorem statement, two routes\n")
    print("| | decls | LOC |")
    print("|---|---:|---:|")
    for label, d in (("baseline closure", base), ("eval-form closure", new)):
        print(f"| {label} | {len(d)} | {loc_of(d)} |")
    cd = {k: base[k] for k in common}
    print(f"| shared by both | {len(cd)} | {loc_of(cd)} |")
    bo = {k: base[k] for k in set(base) - common}
    no = {k: new[k] for k in set(new) - common}
    print(f"| baseline only | {len(bo)} | {loc_of(bo)} |")
    print(f"| eval-form only | {len(no)} | {loc_of(no)} |")

    lin = closures["new: multi_round_correctness_viaRef"]
    ls = closures["new: LogSpace symbolic"]
    bl = closures["new: Blendy symbolic"]
    print("\n### Marginal cost of each further algorithm (symbolic guarantee)\n")
    print("| step | new decls | new LOC | cumulative LOC (route union) |")
    print("|---|---:|---:|---:|")
    seen = {}
    for label, d in (("LinearTimeSC (incl. shared spec + bridge)", lin),
                     ("+ LogSpaceSC", ls), ("+ BlendySC", bl)):
        add = {k: v for k, v in d.items() if k not in seen}
        seen.update(add)
        print(f"| {label} | {len(add)} | {loc_of(add)} | {loc_of(seen)} |")
    print("\nNew declarations per step, by category:")
    seen = {}
    for label, d in (("LinearTimeSC", lin), ("LogSpaceSC", ls), ("BlendySC", bl)):
        add = {k: v for k, v in d.items() if k not in seen}
        seen.update(add)
        table(f"new for {label}", add)

    if "--list" in sys.argv:
        for k, d in closures.items():
            print(f"\n## {k}")
            for name, (m, a, b) in sorted(d.items(), key=lambda x: (x[1][0], x[1][1])):
                print(f"{decl_loc(m, a, b):5d}  {category(name, m):40s} {name}")


if __name__ == "__main__":
    main()
