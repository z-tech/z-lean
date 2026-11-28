import SumcheckProtocol
import ProofComparison
/-!
Print the dependency closure of a set of root declarations.

Usage: `ROOTS=a,b PREFIXES=SumcheckProtocol lake env lean scripts/proof_size/Closure.lean`.

Traversal follows the constants of each declaration's type and value. Only
declarations whose module starts with one of `PREFIXES` (default
`SumcheckProtocol,ProofComparison`) are traversed; this loses nothing for
repo-local code because no dependency (Mathlib, CompPoly) imports the repo.
Output lines:

    DECL <name> <module> <kind> <startLine> <endLine>
    AUX  <name> <module> <kind> <parent> <parentModule> <parentKind> <startLine> <endLine>
                                              -- no source range; `parent` owns its source
    NOSRC <name> <module> <kind>              -- no range and no parent with a range

`<kind>` is `thm`, `def`, `opaque`, `induct`, `ctor`, `rec`, `quot` or `axiom`.
A declaration is `thm` if it is a theorem or its type is a `Prop`.
-/
open Lean Meta Elab Command

def kindOf (ci : ConstantInfo) : MetaM String := do
  match ci with
  | .thmInfo _ => return "thm"
  | .axiomInfo _ => return "axiom"
  | .inductInfo _ => return "induct"
  | .ctorInfo _ => return "ctor"
  | .recInfo _ => return "rec"
  | .quotInfo _ => return "quot"
  | .opaqueInfo _ => return "opaque"
  | .defnInfo _ => return (if ← isProp ci.type then "thm" else "def")

def collect (env : Environment) (prefixes : List String) (roots : List Name) : NameSet := Id.run do
  let mut todo := roots
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some ci := env.find? n | continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := (env.header.moduleNames[idx.toNat]!).toString
    unless prefixes.any (fun p => mod.startsWith p) do continue
    seen := seen.insert n
    let consts := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with
       | some v => v.getUsedConstants
       | none => #[])
    for c in consts do
      unless seen.contains c do todo := c :: todo
  return seen

/-- Nearest prefix of `n` that has a declaration range (e.g. `foo` for `foo.match_1`). -/
partial def parentWithRange (n : Name) : CommandElabM (Option Name) := do
  match n with
  | .str p _ | .num p _ =>
    if p.isAnonymous then return none
    if (← findDeclarationRanges? p).isSome then return some p
    parentWithRange p
  | .anonymous => return none

elab "#closure" : command => do
  let env ← getEnv
  let roots := ((← IO.getEnv "ROOTS").getD "").splitOn "," |>.filter (· ≠ "")
  let prefixes := ((← IO.getEnv "PREFIXES").getD "SumcheckProtocol,ProofComparison").splitOn ","
  let rootNames := roots.map (fun s => s.toName)
  for r in rootNames do
    unless env.contains r do logError m!"unknown root {r}"
  let seen := collect env prefixes rootNames
  for n in seen.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some ci := env.find? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let kind ← liftTermElabM (kindOf ci)
    match ← findDeclarationRanges? n with
    | some rng =>
      IO.println s!"DECL {n} {mod} {kind} {rng.range.pos.line} {rng.range.endPos.line}"
    | none =>
      match ← parentWithRange n with
      | some p =>
        let some pidx := env.getModuleIdxFor? p | continue
        let pmod := env.header.moduleNames[pidx.toNat]!
        let some prng ← findDeclarationRanges? p | continue
        let some pci := env.find? p | continue
        let pkind ← liftTermElabM (kindOf pci)
        IO.println s!"AUX {n} {mod} {kind} {p} {pmod} {pkind} {prng.range.pos.line} {prng.range.endPos.line}"
      | none => IO.println s!"NOSRC {n} {mod} {kind}"

#closure
