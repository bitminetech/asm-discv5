import Lean.Meta.Basic
import Lean.Meta.AppBuilder
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def check (proofModule expectedModule theoremName requirements : Name) : MetaM Unit := do
  let env ← getEnv
  let some proofOrigin := env.getModuleIdxFor? theoremName
    | throwError "missing theorem {theoremName}"
  let some expectedOrigin := env.getModuleIdxFor? requirements
    | throwError "missing requirements {requirements}"
  unless env.getModuleIdx? proofModule == some proofOrigin &&
      env.getModuleIdx? expectedModule == some expectedOrigin do
    throwError "unexpected declaration provider for {theoremName} or {requirements}"
  let .thmInfo declaration ← getConstInfo theoremName
    | throwError "{theoremName} must be a theorem"
  let .defnInfo _ ← getConstInfo requirements
    | throwError "{requirements} must be a definition"
  let expected ← mkAppM `Discv5.Baseline.Equal #[mkConst requirements]
  unless declaration.levelParams.isEmpty do
    throwError "{theoremName} must instantiate the registered target"
  unless ← withTransparency .all <| isDefEq declaration.type expected do
    throwError "type of {theoremName} differs from the pinned statement"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms theoremName
  let forbidden := axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "{theoremName} uses forbidden axioms {forbidden}"
  IO.println s!"AXIOMS PASS {theoremName}: {axioms}"
  for dependency in env.header.moduleNames do
    IO.println s!"DEPENDENCY {dependency}"

def main (args : List String) : IO Unit := do
  let [proofModule, expectedModule, theoremName, requirements] := args.map String.toName
    | throw (IO.userError "usage: CheckEqual PROOF_MODULE EXPECTED_MODULE THEOREM REQUIREMENTS")
  initSearchPath (← findSysroot)
  -- Read declarations without executing candidate initializers.
  let env ← importModules #[{module := expectedModule}, {module := proofModule}] {} (loadExts := false)
  let _ ← (check proofModule expectedModule theoremName requirements).toIO
    {fileName := "CheckEqual", fileMap := default} {env}
