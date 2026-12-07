import LeanChecker.Replay

open Lean

/-- Replay the union of a target's checked proof closures through the same
  kernel routine as leanchecker --fresh, with imported initializers disabled. -/
unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "usage: ReplayEqual PROOF_MODULE [PROOF_MODULE ...]")
  initSearchPath (← findSysroot)
  let imports : Array Import := args.toArray.map fun name => { module := name.toName }
  withImportModules imports {} fun env => do
    discard <| (← mkEmptyEnvironment).replay' env.constants.map₁
  IO.println s!"KERNEL PASS {String.intercalate ", " args}"
