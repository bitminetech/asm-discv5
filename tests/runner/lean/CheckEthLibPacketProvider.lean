import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def loadAt (path : String) (modules : List Name) : IO Environment := do
  initSearchPath (← findSysroot) ((path.splitOn ":").map System.FilePath.mk)
  importModules (modules.map fun module => { module }).toArray {} (loadExts := false)

private def compareExpression (source actual : Expr) : MetaM Unit := do
  unless source.eqv actual || (← withTransparency .all <| isDefEq source actual) do
    throwError "declaration expressions differ"

private def compareDeclaration (source : Environment) (name : Name) : MetaM Unit := do
  let mixed ← getEnv
  try
    let some expected := source.find? name | throwError "missing from isolated provider"
    let some actual := mixed.find? name | throwError "missing from mixed environment"
    let sourceProvider := (source.getModuleIdxFor? name).map fun idx => source.header.moduleNames[idx.toNat]!
    let mixedProvider := (mixed.getModuleIdxFor? name).map fun idx => mixed.header.moduleNames[idx.toNat]!
    unless sourceProvider == mixedProvider do throwError "wrong module provider"
    unless expected.levelParams == actual.levelParams do throwError "universe parameters differ"
    compareExpression expected.type actual.type
    match expected.value? true, actual.value? true with
    | some x, some y => compareExpression x y
    | none, none => pure ()
    | _, _ => throwError "declaration kinds differ"
  catch e =>
    throwError "{name}: {e.toMessageData}"

private def verify (source : Environment) : MetaM Nat := do
  let providers := [`EthLib.Base.ByteOrder, `EthLib.Base.Bytes, `EthLib.Cryptography.Aes.Block,
    `EthLib.Cryptography.Aes.Ctr, `EthLib.Cryptography.Aes.Gcm, `EthLib.Networking.Discv5.Distance,
    `EthLib.Networking.Discv5.Packet]
  let mut names : NameSet := {}
  for provider in providers do
    let some idx := source.getModuleIdx? provider | throwError "missing isolated module {provider}"
    for (name, _) in source.constants.map₁.toList do
      if source.getModuleIdxFor? name == some idx then names := names.insert name
  for root in [`EthLib.Networking.Discv5.Packet.encode, `EthLib.Networking.Discv5.Packet.decode] do
    let (_, closure) := ((CollectAxioms.collect root).run source).run {}
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    unless closure.axioms.all allowed.contains do
      throwError "forbidden axiom in isolated Packet closure for {root}"
    for name in closure.visited.toList do names := names.insert name
  for name in names.toList do compareDeclaration source name
  return names.toList.length

def main (args : List String) : IO Unit := do
  let isolated :: mixed :: expectedModules := args
    | throw (IO.userError "usage: CheckEthLibPacketProvider ISOLATED_PATH MIXED_PATH EXPECTED_MODULE...")
  unless !expectedModules.isEmpty do throw (IO.userError "missing Packet consumer")
  let source ← loadAt isolated [`EthLib.Networking.Discv5.Packet]
  let actual ← loadAt mixed (expectedModules.map String.toName)
  let (count, _, _) ← (verify source).toIO { fileName := "<EthLib Packet provider>", fileMap := default } { env := actual }
  IO.println s!"PASS isolated EthLib Packet declaration closure ({count} declarations)"
