import LeanChecker.Replay
import Lean.Util.CollectAxioms

open Lean Lean.Environment.Replay'

private def targets (args : List String) : IO (List (Name × Name)) :=
  match args with
  | [] => pure []
  | module :: theoremName :: rest => do
    return (module.toName, theoremName.toName) :: (← targets rest)
  | _ => throw (IO.userError "usage: ReplayEqual PROOF_MODULE THEOREM [PROOF_MODULE THEOREM ...]")

/-- Use the LeanChecker kernel routine on the requested theorems. The complete
imported constant map is available to recursively replay their dependencies,
including mutual inductives, constructors, and recursors. -/
unsafe def main (args : List String) : IO Unit := do
  let claims ← targets args
  if claims.isEmpty then
    throw (IO.userError "at least one theorem is required for fresh kernel replay")
  initSearchPath (← findSysroot)
  let imports : Array Import := claims.toArray.map fun (module, _) => { module }
  withImportModules imports {} fun env => do
    let constants := env.constants.map₁
    let mut remaining : NameSet := {}
    for (name, info) in constants.toList do
      if !info.isUnsafe && !info.isPartial then
        remaining := remaining.insert name
    for (module, theoremName) in claims do
      unless env.getModuleIdx? module == env.getModuleIdxFor? theoremName do
        throw (IO.userError s!"unexpected provider for {theoremName}")
      let some (.thmInfo _) := constants[theoremName]?
        | throw (IO.userError s!"missing theorem {theoremName}")
      let (_, collected) := ((Lean.CollectAxioms.collect theoremName).run env).run {}
      let allowed := [`propext, `Classical.choice, `Quot.sound]
      let exceeded := collected.axioms.filter (fun n => !allowed.contains n)
      unless exceeded.isEmpty do
        throw (IO.userError s!"disallowed axioms for {theoremName}: {exceeded}")
      IO.println s!"AXIOM PASS {theoremName} {collected.axioms}"
    let (_, replay) ← StateRefT'.run (s := { env := (← mkEmptyEnvironment).toKernelEnv, remaining }) do
      ReaderT.run (r := { newConstants := constants }) do
        for (_, theoremName) in claims do
          replayConstant theoremName
        checkPostponedConstructors
        checkPostponedRecursors
    for (_, theoremName) in claims do
      let some (.thmInfo _) := replay.env.find? theoremName
        | throw (IO.userError s!"fresh kernel did not check {theoremName}")
    IO.println s!"KERNEL PASS {String.intercalate ", " (claims.map fun (_, name) => name.toString)}"
