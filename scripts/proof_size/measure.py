#!/usr/bin/env python3
"""Proof-size measurement for the evaluation-form prover experiment.

For each route (a set of root theorems), `Closure.lean` computes the transitive
closure of repo-local declarations (types and values, from the Lean
environment). Generated declarations without a source range (`foo._proof_1`,
`foo.match_1`, `foo.eq_1`, `foo.congr_simp`, ...) are attributed to the
declaration that owns their source (`foo`), even when that owner is not itself
referenced.

Counting rule: the *union* of source lines of all owners (so overlapping
ranges are counted once), plus an immediately preceding `omit ... in` line;
block comments `/- -/` (nested, including docstrings) and `--` comments are
removed; nonblank lines are counted. Lines outside declarations (imports,
`namespace`, `variable`, `section`, `open`) are counted for no route.

Roles: every line of a `Properties/` or `ProofComparison/` module, and every
theorem anywhere, is *proof*; a definition in a prover module is *executable*;
other `Src/` definitions are *spec/infra*.

Usage (after `lake build SumcheckProtocol ProofComparison`):

    python3 scripts/proof_size/measure.py [--list] [--compoly]
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

NS = "SumcheckProtocol.EvalRef."
MP = "SumcheckProtocol.MultilinearProver."
PC = "ProofComparison."
ROUTES = {
    "S0 original symbolic (multi_round_correctness)": [MP + "multi_round_correctness"],
    "S1 MSB-native symbolic (comparison)": [PC + "multi_round_correctness_msb"],
    "S2 interpolation symbolic (comparison)": [PC + "Interp.multi_round_correctness_interp"],
    "E  eval-form (multi_round_correctness_viaRef)": [NS + "multi_round_correctness_viaRef"],
    "E  LinearTime = ref": [NS + "multilinearProverEvalForm_eq_refTranscript"],
    "E  symbolic bridge": [NS + "refTranscript_toEvalTable"],
    "E  LogSpace = ref": [NS + "logSpaceProver_eq_refTranscript"],
    "E  LogSpace symbolic": [NS + "logSpaceProver_correct"],
    "E  Blendy = ref": [NS + "blendyProver_eq_refTranscript"],
    "E  Blendy symbolic": [NS + "blendyProver_correct"],
}
# Optional routes may be absent from older trees (e.g. when measuring a past commit).
# They are skipped *only* when Lean reports an unknown root; any other failure
# (compile error, stale build) aborts. A missing required root also aborts.
OPTIONAL = {"S1 MSB-native symbolic (comparison)", "S2 interpolation symbolic (comparison)",
            "E  symbolic bridge"}

EXEC_MODULES = {"Src.LogSpaceProver", "Src.BlendyProver", "Src.LagrangeStream"}
LINEAR_ALGO = {"computeS0S1_msb", "fold_msb_succ", "multilinearProverEvalForm"}
SUBST_GROUP = {
    "substRound0_preserves_multilinear", "SubstRound0PreservesMultilinear",
    "fromCMvPolynomial_substRound0_symm", "fromCMvPolynomial_substRound0",
    "degreeOf_polynomial_eval_C_le_sup",
}
AREAS = {
    "Src.MultilinearProver": "pre-existing defs",
    "Src.LogSpaceProver": "LogSpaceSC",
    "Src.BlendyProver": "BlendySC",
    "Src.LagrangeStream": "shared streaming",
    "Src.BoolIndex": "shared index layer",
    "Properties.BoolIndex": "shared index layer",
    "Src.EvalRef": "eval-form spec",
    "Properties.EvalRef.Basic": "shared eval-form math",
    "Properties.EvalRef.PartialEval": "shared eval-form math",
    "Properties.EvalRef.Streaming": "shared streaming",
    "Properties.EvalRef.SymbolicBridge": "shared symbolic bridge",
    "Properties.EvalRef.Interpolation": "shared symbolic bridge",
    "Properties.EvalRef.Symbolic": "symbolic corollaries",
    "Properties.EvalRef.LinearTime": "LinearTimeSC",
    "Properties.EvalRef.LogSpace": "LogSpaceSC",
    "Properties.EvalRef.Blendy": "BlendySC",
    "Properties.MultilinearProver": "original symbolic proof",
    "Properties.MultilinearProverBridge": "original symbolic proof",
    "Properties.Lemmas.Hypercube": "original symbolic proof",
}


def short_module(module):
    return module.replace("SumcheckProtocol.", "", 1)


def area(name, module):
    if module == "ProofComparison.SymbolicMSB":
        return "S1 MSB-native symbolic proof"
    if module == "ProofComparison.SymbolicInterp":
        return "S2 interpolation symbolic proof"
    if module.startswith("CompPoly"):
        return "CompPoly"
    m = short_module(module)
    leaf = name.split(".")[-1]
    if m == "Src.SubstRound0" or leaf in SUBST_GROUP:
        return "pre-existing substRound0 lemmas"
    if m == "Src.MultilinearProver" and leaf in LINEAR_ALGO:
        return "LinearTimeSC"
    return AREAS.get(m, "pre-existing defs")


def role(name, module, kind):
    m = short_module(module)
    if kind == "thm" or m.startswith("Properties") or module.startswith("ProofComparison"):
        return "proof"
    if m in EXEC_MODULES or (m == "Src.MultilinearProver" and name.split(".")[-1] in LINEAR_ALGO):
        return "exec"
    return "spec"


def module_path(module):
    parts = module.split(".")
    if parts[0] == "CompPoly":
        return os.path.join(ROOT, ".lake", "packages", "CompPoly", *parts) + ".lean"
    return os.path.join(ROOT, *parts) + ".lean"


def strip_comments(text):
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth > 0:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


_files = {}


def file_lines(module):
    if module not in _files:
        with open(module_path(module), encoding="utf-8") as fh:
            raw = fh.read().split("\n")
        _files[module] = (raw, strip_comments("\n".join(raw)).split("\n"))
    return _files[module]


def owner_lines(module, start, end):
    """Counted (module, line) pairs of a declaration range."""
    raw, stripped = file_lines(module)
    s = start
    if s >= 2 and re.match(r"^\s*omit\b.*\bin\s*$", raw[s - 2]):
        s -= 1
    return {(module, k) for k in range(s, end + 1) if stripped[k - 1].strip()}


class MissingRoot(Exception):
    """Lean reported `unknown root` for some of a route's roots (and nothing else)."""


class Closure:
    def __init__(self, roots, prefixes="SumcheckProtocol,ProofComparison"):
        env = dict(os.environ, ROOTS=",".join(roots), PREFIXES=prefixes)
        res = subprocess.run(["lake", "env", "lean", "scripts/proof_size/Closure.lean"],
                             cwd=ROOT, env=env, capture_output=True, text=True)
        out = res.stdout + res.stderr
        errors = [ln for ln in out.splitlines() if "error" in ln]
        missing = re.findall(r"unknown root (\S+)", out)
        if missing and len(missing) == len(errors):
            raise MissingRoot(", ".join(missing))
        if res.returncode != 0 or errors:
            raise RuntimeError(f"Closure.lean failed for {roots}:\n{out}")
        self.owners = {}   # owner name -> (module, kind, start, end)
        self.decls, self.aux, self.nosrc = set(), [], []
        for line in res.stdout.splitlines():
            f = line.split()
            if f[0] == "DECL":
                _, name, mod, kind, a, b = f
                self.decls.add(name)
                self.owners[name] = (mod, kind, int(a), int(b))
            elif f[0] == "AUX":
                _, name, mod, kind, parent, pmod, pkind, a, b = f
                self.aux.append((name, mod, parent, pmod))
                self.owners.setdefault(parent, (pmod, pkind, int(a), int(b)))
            elif f[0] == "NOSRC":
                self.nosrc.append(f[1:])
        # an AUX decl may be attributed to an owner outside the traversed packages
        # (e.g. an instance helper generated into a CompPoly module); drop those.
        pre = tuple(prefixes.split(","))
        self.owners = {k: v for k, v in self.owners.items() if v[0].startswith(pre)}
        self.line_owner = {}
        self.overlap = 0
        for name in sorted(self.owners):
            mod, kind, a, b = self.owners[name]
            for ln in owner_lines(mod, a, b):
                if ln in self.line_owner:
                    self.overlap += 1
                else:
                    self.line_owner[ln] = name

    def lines(self, module_prefix=None):
        return {ln for ln in self.line_owner
                if module_prefix is None or ln[0].startswith(module_prefix)}

    def classify(self, lines):
        rows = {}
        for ln in lines:
            name = self.line_owner[ln]
            mod, kind, _, _ = self.owners[name]
            key = area(name, mod)
            rows.setdefault(key, {"proof": 0, "exec": 0, "spec": 0, "owners": set()})
            rows[key][role(name, mod, kind)] += 1
            rows[key]["owners"].add(name)
        return rows


def print_rows(title, rows):
    print(f"\n### {title}\n")
    print("| area | decls | proof | executable | spec/infra | total |")
    print("|---|---:|---:|---:|---:|---:|")
    tot = {"proof": 0, "exec": 0, "spec": 0, "n": 0}
    for k in sorted(rows):
        r = rows[k]
        t = r["proof"] + r["exec"] + r["spec"]
        print(f"| {k} | {len(r['owners'])} | {r['proof']} | {r['exec']} | {r['spec']} | {t} |")
        for c in ("proof", "exec", "spec"):
            tot[c] += r[c]
        tot["n"] += len(r["owners"])
    print(f"| **total** | {tot['n']} | {tot['proof']} | {tot['exec']} | {tot['spec']} | "
          f"{tot['proof'] + tot['exec'] + tot['spec']} |")


class Merged:
    """Union of several closures (line ownership taken from the first that has a line)."""

    def __init__(self, cls):
        self.owners, self.line_owner = {}, {}
        for c in cls:
            self.owners.update(c.owners)
            for ln, o in c.line_owner.items():
                self.line_owner.setdefault(ln, o)

    classify = Closure.classify


def main():
    cl, skipped = {}, {}
    for label, roots in ROUTES.items():
        try:
            cl[label] = Closure(roots)
        except MissingRoot as e:
            if label not in OPTIONAL:
                sys.exit(f"required route {label!r}: unknown root(s) {e}")
            skipped[label] = str(e)
    if skipped:
        print("## Skipped optional routes (root not in this tree)\n")
        for label, roots in skipped.items():
            print(f"- {label}: {roots}")
        print()

    print("## Audit\n")
    print("| route | owners | of which generated-only | AUX decls | AUX in other module "
          "| no source | overlapping lines |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for label, c in cl.items():
        pulled = len(set(c.owners) - c.decls)
        cross = sum(1 for (_, mod, _, pmod) in c.aux if mod != pmod)
        print(f"| {label} | {len(c.owners)} | {pulled} | {len(c.aux)} | {cross} | "
              f"{len(c.nosrc)} | {c.overlap} |")

    for label, c in cl.items():
        print_rows(label, c.classify(c.lines()))

    def compare(a, b):
        A, B = cl[a].lines(), cl[b].lines()
        print(f"\n### {a}  vs  {b}\n")
        print("| | LOC | proof LOC |")
        print("|---|---:|---:|")
        m = Merged([cl[a], cl[b]])
        for label, s in ((a, A), (b, B), ("shared", A & B), (a + " only", A - B),
                         (b + " only", B - A)):
            rows = m.classify(s)
            print(f"| {label} | {len(s)} | {sum(r['proof'] for r in rows.values())} |")

    s0 = "S0 original symbolic (multi_round_correctness)"
    s1 = "S1 MSB-native symbolic (comparison)"
    s2 = "S2 interpolation symbolic (comparison)"
    e = "E  eval-form (multi_round_correctness_viaRef)"
    print("\n## Milestone 1: same algorithm, statement and assumptions")
    for a, b in ((s0, e), (s1, e), (s2, e), (s0, s1), (s1, s2), (s0, s2)):
        if a in cl and b in cl:
            compare(a, b)

    print("\n## Marginal and cumulative cost (symbolic guarantee)\n")
    print("| step | new LOC | new proof LOC | cumulative LOC | cumulative proof LOC |")
    print("|---|---:|---:|---:|---:|")
    seen = set()
    seq = [("LinearTimeSC (incl. shared spec + bridge)", e), ("+ LogSpaceSC", "E  LogSpace symbolic"),
           ("+ BlendySC", "E  Blendy symbolic")]
    merged = Merged([cl[k] for _, k in seq])
    steps = []
    for label, k in seq:
        new = cl[k].lines() - seen
        seen |= new
        steps.append((label, new))
        cum = merged.classify(seen)
        nr = merged.classify(new)
        print(f"| {label} | {len(new)} | {sum(r['proof'] for r in nr.values())} | {len(seen)} | "
              f"{sum(r['proof'] for r in cum.values())} |")
    for label, new in steps:
        print_rows(f"new lines for {label}", merged.classify(new))

    if "--compoly" in sys.argv:
        print("\n## CompPoly declarations used (not part of the repo; for context)\n")
        print("| route | CompPoly owners | CompPoly LOC |")
        print("|---|---:|---:|")
        for label, roots in ROUTES.items():
            if label not in cl:
                continue
            c = Closure(roots, "SumcheckProtocol,ProofComparison,CompPoly")
            lines = c.lines("CompPoly")
            owners = {c.line_owner[ln] for ln in lines}
            print(f"| {label} | {len(owners)} | {len(lines)} |")

    if "--list" in sys.argv:
        for label, c in cl.items():
            print(f"\n## {label}")
            per = {}
            for ln, o in c.line_owner.items():
                per[o] = per.get(o, 0) + 1
            for o in sorted(per, key=lambda o: (c.owners[o][0], c.owners[o][2])):
                mod, kind, _, _ = c.owners[o]
                flag = "" if o in c.decls else "  [via generated decl]"
                print(f"{per[o]:5d}  {role(o, mod, kind):5s} {area(o, mod):32s} {o}{flag}")
            for x in c.nosrc:
                print(f"  NOSRC {' '.join(x)}")


if __name__ == "__main__":
    main()
