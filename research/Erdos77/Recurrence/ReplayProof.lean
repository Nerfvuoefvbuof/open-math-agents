import Lean.CoreM
import Lean.Replay

/-!
Recheck the declarations of the supplied proof modules with Lean's
kernel replay, using only their external dependencies as a base.
This optional check runs after compilation. The proof does not import it.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  if names.isEmpty then throw <| IO.userError "Supply the proof module names."
  let mut base : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut theorems : Nat := 0
  for name in names do
    let file ← findOLean name
    let parts ← readModuleDataParts #[file]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"Missing data in {name}"
    for imp in data.imports do
      unless names.contains imp.module || base.any (·.module == imp.module) do
        base := base.push imp
    for ci in data.constants do
      if ci.isAxiom then throw <| IO.userError s!"Unexpected local axiom {ci.name}"
      if ci.isTheorem then theorems := theorems + 1
      decls := decls.insert ci.name ci
  let target := `RamseyGrowth.deficit_forbidden
  unless decls.contains target do
    throw <| IO.userError "The final theorem was not in the supplied modules."
  let (_, s) ← importModulesCore base |>.run
  let env ← finalizeImport s base {} 0 false false
  if (env.toKernelEnv.find? target).isSome then throw <| IO.userError "The base already contains the theorem."
  let checked ← env.replay decls
  let kernel := checked.toKernelEnv
  for (name, ci) in decls.toList do
    if ci.isTheorem then
      let some (.thmInfo result) := kernel.find? name
        | throw <| IO.userError s!"Missing theorem after replay: {name}"
      unless result.type == ci.type do throw <| IO.userError s!"Type mismatch: {name}"
  unless (kernel.find? target).isSome do throw <| IO.userError "Missing final theorem"
  IO.println s!"Kernel replay passed for {names.length} proof modules ({theorems} theorem declarations)."
  IO.println s!"Checked {target} against the external dependencies."
