import Lean.Meta.Basic
import Lean.Meta.AppBuilder
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def check (proofModule expectedModule theoremName requirements : Name)
    (callees loadOnly : List Name) : MetaM Unit := do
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
  let expected ← mkAppM `Crypto.Baseline.Stateless.Equal #[mkConst requirements]
  unless declaration.levelParams.isEmpty do
    throwError "{theoremName} must instantiate the registered target"
  unless ← withTransparency .all <| isDefEq declaration.type expected do
    throwError "type of {theoremName} differs from the pinned statement"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let (_, closure) := ((CollectAxioms.collect theoremName).run env).run {}
  let axioms := closure.axioms
  let forbidden := axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "{theoremName} uses forbidden axioms {forbidden}"
  for callee in callees do
    unless closure.visited.contains callee do
      throwError "{theoremName} does not depend on the registered callee theorem {callee}"
  for module in loadOnly do
    let some provider := env.getModuleIdx? module
      | throwError "missing registered load-only module {module}"
    for name in closure.visited.toList do
      if env.getModuleIdxFor? name == some provider then
        throwError "{theoremName} depends on load-only declaration {name}"
    IO.println s!"LOAD ONLY PASS {theoremName} {module}"
  IO.println s!"AXIOMS PASS {theoremName}: {axioms}"
  for dependency in env.header.moduleNames do
    IO.println s!"DEPENDENCY {dependency}"

def main (args : List String) : IO Unit := do
  let proofModule :: expectedModule :: theoremName :: requirements :: dependencies := args
    | throw (IO.userError "usage: CheckEqual PROOF_MODULE EXPECTED_MODULE THEOREM REQUIREMENTS [CALLEE ...] [!LOAD_ONLY_MODULE ...]")
  let (loadOnly, callees) := dependencies.partition (·.startsWith "!")
  let loadOnly := loadOnly.map fun module => (module.drop 1).toString.toName
  let proofModule := proofModule.toName
  let expectedModule := expectedModule.toName
  initSearchPath (← findSysroot)
  -- Read declarations without executing candidate initializers.
  let env ← importModules #[{module := expectedModule}, {module := proofModule}] {} (loadExts := false)
  let _ ← (check proofModule expectedModule theoremName.toName requirements.toName
    (callees.map String.toName) loadOnly).toIO
    {fileName := "CheckEqual", fileMap := default} {env}
