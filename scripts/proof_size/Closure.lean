import SumcheckProtocol
/-!
Print the repo-local dependency closure of a set of root declarations.

Usage: `lake env lean scripts/proof_size/Closure.lean` (roots are read from the
environment variable `ROOTS`, comma separated). Output lines:

    DECL <name> <module> <startLine> <endLine>

Only declarations whose module starts with one of the prefixes in `PREFIXES`
(default `SumcheckProtocol`) are reported/traversed. Auxiliary compiler
declarations without a source range are traversed but not reported.
-/
open Lean Meta Elab Command

partial def collect (env : Environment) (prefixes : List String)
    (todo : List Name) (seen : NameSet) : NameSet := Id.run do
  let mut todo := todo
  let mut seen := seen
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

elab "#closure" : command => do
  let env ← getEnv
  let roots := ((← IO.getEnv "ROOTS").getD "").splitOn "," |>.filter (· ≠ "")
  let prefixes := ((← IO.getEnv "PREFIXES").getD "SumcheckProtocol").splitOn ","
  let rootNames := roots.map (fun s => s.toName)
  for r in rootNames do
    unless env.contains r do logError m!"unknown root {r}"
  let seen := collect env prefixes rootNames {}
  for n in seen.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    match ← findDeclarationRanges? n with
    | some rng =>
      IO.println s!"DECL {n} {mod} {rng.range.pos.line} {rng.range.endPos.line}"
    | none => pure ()

#closure
