import ImmersionAssembly
import Lean.Util.FoldConsts

open Lean

set_option warningAsError true

private def proofRoots : Array Name := #[
  ``ImmersionAssembly.FiniteMultigraph.wqo,
  ``ImmersionAssembly.FiniteGraph.ordered_fixed_clique,
  ``ImmersionAssembly.FiniteMultigraph.finite_obstructions
]

/-- Follow constants in declaration values, including opaque theorem proofs. -/
private def reachableValues (env : Environment) : Std.HashSet Name := Id.run do
  let mut pending := proofRoots
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if !visited.contains name then
      visited := visited.insert name
      if let some value := (env.find? name).bind (·.value? (allowOpaque := true)) then
        pending := pending ++ value.getUsedConstants
  return visited

run_cmd do
  let env ← getEnv
  let reachable := reachableValues env
  let table ← IO.FS.readFile "scripts/table-declarations.txt"
  let mut missing : Array String := #[]
  for line in table.splitOn "\n" do
    if !line.trimAscii.isEmpty then
      let [label, declaration] := line.splitOn "\t"
        | throwError "Expected a tab-separated row label and declaration in {line}"
      let name := declaration.toName
      unless env.contains name do
        throwError "Unknown declaration {declaration} for {label}"
      let used := reachable.contains name
      IO.println s!"{label}\t{declaration}\t{if used then "reachable" else "not reachable"}"
      -- The table appends a comma and description to each companion lemma.
      unless used || (label.startsWith "Lemma " && label.contains ',') do
        missing := missing.push label
  unless missing.isEmpty do
    throwError "Missing proof dependencies for {String.intercalate ", " missing.toList}"
