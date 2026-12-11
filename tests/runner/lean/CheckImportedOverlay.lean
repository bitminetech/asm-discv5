import Lean.Meta.AppBuilder
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def atPath (path : String) (modules : List Name) : IO Environment := do
  let sysroot ← findSysroot
  initSearchPath sysroot ((path.splitOn ":").map System.FilePath.mk)
  importModules (modules.map fun module => {module}).toArray {} (loadExts := false)

private def expressionAgrees (expected actual : Expr) : MetaM Bool := do
  if expected.eqv actual then return true
  withTransparency .all <| isDefEq expected actual

private def compareDeclaration (source : Environment) (name : Name) : MetaM Unit := do
  let actual ← getEnv
  let some before := source.find? name
    | throwError "missing source declaration {name}"
  let some after := actual.find? name
    | throwError "missing mixed declaration {name}"
  unless before.levelParams == after.levelParams do
    throwError "universe parameters differ for {name}"
  unless ← expressionAgrees before.type after.type do
    throwError "type differs for {name}"
  match before.value? true, after.value? true with
  | some b, some a =>
    unless ← expressionAgrees b a do throwError "value differs for {name}"
  | none, none => pure ()
  | _, _ => throwError "declaration kind differs for {name}"

private def checkModule (source : Environment) (module : Name) : MetaM Nat := do
  let some provider := source.getModuleIdx? module
    | throwError "no module {module}"
  let names := source.constants.map₁.toList.filterMap fun (name, _) =>
    if source.getModuleIdxFor? name == some provider then some name else none
  for name in names do compareDeclaration source name
  pure names.length

private def checkClosure (source : Environment) (theoremName : Name) : MetaM Nat := do
  let (_, closure) := ((CollectAxioms.collect theoremName).run source).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := closure.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "imported theorem uses forbidden axioms {forbidden}"
  let names := closure.visited.toList
  for name in names do compareDeclaration source name
  return names.length

private def checkImportedTheorem (source : Environment) (module theoremName requirements : Name) : MetaM Nat := do
  let actual ← getEnv
  let some provider := source.getModuleIdx? module
    | throwError "missing imported module {module}"
  let some (.thmInfo theoremDecl) := source.find? theoremName
    | throwError "missing imported theorem {theoremName}"
  unless source.getModuleIdxFor? theoremName == some provider &&
      actual.getModuleIdx? module == actual.getModuleIdxFor? theoremName do
    throwError "wrong declaration provider for {theoremName}"
  let expected ← mkAppM `Crypto.Baseline.Stateless.Equal #[mkConst requirements]
  unless ← expressionAgrees theoremDecl.type expected do
    throwError "imported theorem type differs from the pinned requirements"
  checkClosure source theoremName

def main (args : List String) : IO Unit := do
  let discv :: crypto :: mixed :: module :: theoremName :: requirements :: expectedModules := args
    | throw (IO.userError "usage: CheckImportedOverlay LOCAL_PATH UPSTREAM_PATH MIXED_PATH MODULE THEOREM REQUIREMENTS EXPECTED...")
  unless !expectedModules.isEmpty do throw (IO.userError "missing imported-proof consumers")
  let localEnv ← atPath discv [`Proofs.Baseline]
  let localBytes ← atPath discv [`EthLib.Base.Bytes]
  let upstream ← atPath crypto [module.toName]
  let copy ← if module.toName == `Proofs.Keccak256.ARM64Equal then
    some <$> atPath discv [`Equal.Discv5CopyARM64]
  else
    pure none
  let combined ← atPath mixed (expectedModules.map String.toName)
  let counts ← (do
    let a ← checkModule localEnv `Proofs.Baseline
    let b ← checkModule localBytes `EthLib.Base.Bytes
    let c ← checkModule upstream `Proofs.Baseline
    let d ← checkModule upstream `EthLib.Base.Bytes
    let declarations ← checkImportedTheorem upstream module.toName theoremName.toName requirements.toName
    let copyDeclarations ← match copy with
      | none => pure 0
      | some original => checkClosure original `ARM64.discv5_copy.equal
    return [a, b, c, d, declarations, copyDeclarations] : MetaM (List Nat)).toIO {fileName := "CheckImportedOverlay", fileMap := default} {env := combined}
  IO.println s!"IMPORTED DECLARATIONS PASS {theoremName} {counts.1}"
