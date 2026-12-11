import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def loadAt (path : String) (modules : List Name) : IO Environment := do
  initSearchPath (← findSysroot) ((path.splitOn ":").map System.FilePath.mk)
  importModules (modules.map fun module => { module }).toArray {} (loadExts := false)

private def compareExpression (source actual : Expr) : MetaM Unit := do
  unless source.eqv actual || (← withTransparency .all <| isDefEq source actual) do
    throwError "declaration expressions differ"

private def translatedName (namespaced : Bool) (name : Name) : Name :=
  if !namespaced then name
  else if name == `instReprByteArray_ethLib then `instReprByteArray_ethLibPacket
  else translate name
where
  translate : Name → Name
    | .anonymous => .anonymous
    | .str parent text => .str (translate parent) (if text == "EthLib" then "EthLibPacket" else text)
    | .num parent index => .num (translate parent) index

private def translatedLevel (namespaced : Bool) : Level → Level
  | .zero => .zero
  | .succ next => .succ (translatedLevel namespaced next)
  | .max left right => .max (translatedLevel namespaced left) (translatedLevel namespaced right)
  | .imax left right => .imax (translatedLevel namespaced left) (translatedLevel namespaced right)
  | .param name => .param (translatedName namespaced name)
  | .mvar name => .mvar name

private partial def translatedExpression (namespaced : Bool) (expression : Expr) : Expr :=
  if !namespaced then expression else
    expression.replace fun part =>
      match part with
      | .const name levels =>
        let target := translatedName namespaced name
        some (.const target (levels.map (translatedLevel namespaced)))
      | .sort level => some (.sort (translatedLevel namespaced level))
      | .proj name index term =>
        let target := translatedName namespaced name
        if target == name then none else some (.proj target index (translatedExpression namespaced term))
      | .lit (.strVal text) =>
        let target := text.replace "EthLib." "EthLibPacket."
        if target == text then none else some (.lit (.strVal target))
      | _ => none

private def compareDeclaration (source : Environment) (name : Name) (namespaced : Bool) : MetaM Unit := do
  let mixed ← getEnv
  try
    let some expected := source.find? name | throwError "missing from isolated provider"
    let target := translatedName namespaced name
    let some actual := mixed.find? target | throwError "missing from mixed environment"
    let sourceProvider := (source.getModuleIdxFor? name).map fun idx => source.header.moduleNames[idx.toNat]!
    let mixedProvider := (mixed.getModuleIdxFor? target).map fun idx => mixed.header.moduleNames[idx.toNat]!
    unless (sourceProvider.map (translatedName namespaced)) == mixedProvider do throwError "wrong module provider"
    unless expected.levelParams.map (translatedName namespaced) == actual.levelParams do throwError "universe parameters differ {expected.levelParams} {actual.levelParams}"
    compareExpression (translatedExpression namespaced expected.type) actual.type
    match expected.value? true, actual.value? true with
    | some x, some y => compareExpression (translatedExpression namespaced x) y
    | none, none => pure ()
    | _, _ => throwError "declaration kinds differ"
  catch e =>
    throwError "{name}: {e.toMessageData}"

private def verify (source : Environment) (namespaced : Bool) : MetaM Nat := do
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
  for name in names.toList do compareDeclaration source name namespaced
  return names.toList.length

def main (args : List String) : IO Unit := do
  let namespaced := args.head? == some "--namespaced"
  let isolated :: mixed :: expectedModules := if namespaced then args.drop 1 else args
    | throw (IO.userError "usage: CheckEthLibPacketProvider [--namespaced] ISOLATED_PATH MIXED_PATH EXPECTED_MODULE...")
  unless !expectedModules.isEmpty do throw (IO.userError "missing Packet consumer")
  let source ← loadAt isolated [`EthLib.Networking.Discv5.Packet]
  let actual ← loadAt mixed (expectedModules.map String.toName)
  let (count, _, _) ← (verify source namespaced).toIO { fileName := "<EthLib Packet provider>", fileMap := default } { env := actual }
  IO.println s!"PASS isolated EthLib Packet declaration closure ({count} declarations)"
