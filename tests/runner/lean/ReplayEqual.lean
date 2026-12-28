import LeanChecker.Replay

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
  let (supportArgs, claimArgs) := args.partition (·.startsWith "!")
  let supporting := supportArgs.map fun arg => (arg.drop 1).toString.toName
  let claims ← targets claimArgs
  if claims.isEmpty then
    throw (IO.userError "at least one theorem is required for fresh kernel replay")
  initSearchPath (← findSysroot)
  let imports : Array Import := ((claims.map Prod.fst ++ supporting).eraseDups).toArray.map fun module => { module }
  withImportModules imports {} fun env => do
    let constants := env.constants.map₁
    let mut remaining : NameSet := {}
    for (name, info) in constants.toList do
      if !info.isUnsafe && !info.isPartial then
        remaining := remaining.insert name
    let mut supportByIndex : Std.HashMap ModuleIdx (Name × Bool) := {}
    for module in supporting do
      let some index := env.getModuleIdx? module
        | throw (IO.userError s!"missing supporting module {module} in the imported proof closure")
      if supportByIndex.contains index then
        throw (IO.userError s!"duplicate supporting module {module}")
      let hasReplayableDecls :=
        if h : index.toNat < env.header.moduleData.size then
          env.header.moduleData[index.toNat].constants.any fun info => !info.isUnsafe && !info.isPartial
        else
          true
      supportByIndex := supportByIndex.insert index (module, !hasReplayableDecls)
    let mut supportDeclarations := #[]
    if !supporting.isEmpty then
      for name in remaining.toList do
        if let some index := env.getModuleIdxFor? name then
          if let some (module, _) := supportByIndex[index]? then
            supportDeclarations := supportDeclarations.push name
            supportByIndex := supportByIndex.insert index (module, true)
    for (_, module, found) in supportByIndex.toList do
      unless found do
        throw (IO.userError s!"supporting module {module} has no declarations for fresh kernel replay")
    for (module, theoremName) in claims do
      unless env.getModuleIdx? module == env.getModuleIdxFor? theoremName do
        throw (IO.userError s!"unexpected provider for {theoremName}")
      let some (.thmInfo _) := constants[theoremName]?
        | throw (IO.userError s!"missing theorem {theoremName}")
    let (_, replay) ← StateRefT'.run (s := { env := (← mkEmptyEnvironment).toKernelEnv, remaining }) do
      ReaderT.run (r := { newConstants := constants }) do
        for (_, theoremName) in claims do
          replayConstant theoremName
        for name in supportDeclarations do
          replayConstant name
        checkPostponedConstructors
        checkPostponedRecursors
    for (_, theoremName) in claims do
      let some (.thmInfo _) := replay.env.find? theoremName
        | throw (IO.userError s!"fresh kernel did not check {theoremName}")
    for name in supportDeclarations do
      unless (replay.env.find? name).isSome do
        throw (IO.userError s!"fresh kernel did not check supporting declaration {name}")
    if !supporting.isEmpty then
      IO.println s!"KERNEL PASS identity support ({supporting.length} modules, {supportDeclarations.size} declarations)"
    IO.println s!"KERNEL PASS {String.intercalate ", " (claims.map fun (_, name) => name.toString)}"
