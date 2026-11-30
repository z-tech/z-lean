#!/usr/bin/env python3
"""Count nonblank, noncomment lines in repository-local proof dependencies."""
import os
import re
import subprocess
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PREFIXES = ("SumcheckProtocol", "ProofComparison")


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


@cache
def source(module):
    text = (ROOT / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
    return text.split("\n"), strip_comments(text).split("\n")


def closure(theorem):
    result = subprocess.run(
        ["lake", "env", "lean", "scripts/proof_size/Closure.lean"],
        cwd=ROOT, env=dict(os.environ, ROOTS=theorem, PREFIXES=",".join(PREFIXES)),
        capture_output=True, text=True,
    )
    if result.returncode or re.search(r"\berror:", result.stdout + result.stderr):
        raise RuntimeError(result.stdout + result.stderr)

    lines, proofs = set(), set()
    for line in result.stdout.splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "NOSRC":
            raise RuntimeError(f"Missing source range: {line}")
        if fields[0] == "DECL":
            _, _, module, kind, start, end = fields
        elif fields[0] == "AUX":
            _, _, _, _, _, module, kind, start, end = fields
        else:
            continue
        if not module.startswith(PREFIXES):
            continue
        raw, stripped = source(module)
        start, end = int(start), int(end)
        if start >= 2 and re.match(r"^\s*omit\b.*\bin\s*$", raw[start - 2]):
            start -= 1
        span = {(module, i) for i in range(start, end + 1) if stripped[i - 1].strip()}
        lines |= span
        if kind == "thm" or module.startswith(("SumcheckProtocol.Properties", "ProofComparison")):
            proofs |= span
    if not lines:
        raise RuntimeError(f"Empty dependency closure: {theorem}")
    return lines, proofs


def main():
    routes = {
        "Original symbolic": "SumcheckProtocol.MultilinearProver.multi_round_correctness",
        "Symbolic without bit reversal": "ProofComparison.multi_round_correctness_msb",
        "Symbolic using interpolation": "ProofComparison.Interp.multi_round_correctness_interp",
        "Evaluation form using interpolation": "SumcheckProtocol.EvalRef.multi_round_correctness_viaRef",
    }
    measurements = {label: closure(root) for label, root in routes.items()}
    print("| LinearTimeSC correctness proof | Total LOC | Proof LOC |")
    print("|---|---:|---:|")
    for label, (lines, proofs) in measurements.items():
        print(f"| {label} | {len(lines)} | {len(proofs)} |")

    seen, proof_seen = measurements["Evaluation form using interpolation"]
    print("\n| Prover | Additional LOC | Additional proof LOC | Cumulative LOC |")
    print("|---|---:|---:|---:|")
    print(f"| LinearTimeSC | {len(seen)} | {len(proof_seen)} | {len(seen)} |")
    for label, theorem in [("LogSpaceSC", "logSpaceProver_correct"),
                           ("BlendySC", "blendyProver_correct")]:
        lines, proofs = closure("SumcheckProtocol.EvalRef." + theorem)
        new = lines - seen
        seen = seen | lines
        print(f"| {label} | {len(new)} | {len(new & proofs)} | {len(seen)} |")


if __name__ == "__main__":
    main()
