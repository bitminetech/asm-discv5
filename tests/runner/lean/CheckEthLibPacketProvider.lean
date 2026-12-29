import Lean.Elab.Term
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta Elab Term

elab "current_file_path" : term => do
  return mkStrLit (← getFileName)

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

private def dumpIsolated (snapFile : System.FilePath) (isolatedPath : String) : IO Unit := do
  let source ← loadAt isolatedPath [`EthLib.Networking.Discv5.Packet]
  let providers := [`EthLib.Base.ByteOrder, `EthLib.Base.Bytes, `EthLib.Cryptography.Aes.Block,
    `EthLib.Cryptography.Aes.Ctr, `EthLib.Cryptography.Aes.Gcm, `EthLib.Networking.Discv5.Distance,
    `EthLib.Networking.Discv5.Packet]
  let mut names : NameSet := {}
  for provider in providers do
    let some idx := source.getModuleIdx? provider | throw (IO.userError s!"missing isolated module {provider}")
    let modData := source.header.moduleData[idx.toNat]!
    for name in modData.constNames do
      if source.getModuleIdxFor? name == some idx then names := names.insert name
  for root in [`EthLib.Networking.Discv5.Packet.encode, `EthLib.Networking.Discv5.Packet.decode] do
    let (_, closure) := ((CollectAxioms.collect root).run source).run {}
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    unless closure.axioms.all allowed.contains do
      throw (IO.userError s!"forbidden axiom in isolated Packet closure for {root}")
    for name in closure.visited.toList do names := names.insert name
  let list := names.toList
  let mut constNames : Array Name := Array.mkEmpty list.length
  let mut infos : Array ConstantInfo := Array.mkEmpty list.length
  let mut origins : Array Name := Array.mkEmpty list.length
  for name in list do
    let some expected := source.find? name | throw (IO.userError s!"missing from isolated provider: {name}")
    let sourceProvider := (source.getModuleIdxFor? name).map fun idx => source.header.moduleNames[idx.toNat]!
    constNames := constNames.push name
    infos := infos.push expected
    origins := origins.push (sourceProvider.getD .anonymous)
  saveModuleData snapFile `EthLibPacketProviderSnapshot {
    isModule := false
    imports := #[]
    constNames := constNames
    constants := infos
    extraConstNames := origins
    entries := #[]
  }

private def compareSnapshotDeclaration (name : Name) (expected : ConstantInfo) (sourceProvider : Option Name)
    (namespaced : Bool) : MetaM Unit := do
  let mixed ← getEnv
  try
    let target := translatedName namespaced name
    let some actual := mixed.find? target | throwError "missing from mixed environment"
    let mixedProvider := (mixed.getModuleIdxFor? target).map fun idx => mixed.header.moduleNames[idx.toNat]!
    unless (sourceProvider.map (translatedName namespaced)) == mixedProvider do throwError "wrong module provider"
    unless expected.levelParams.map (translatedName namespaced) == actual.levelParams do
      throwError "universe parameters differ {expected.levelParams} {actual.levelParams}"
    compareExpression (translatedExpression namespaced expected.type) actual.type
    match expected.value? true, actual.value? true with
    | some x, some y => compareExpression (translatedExpression namespaced x) y
    | none, none => pure ()
    | _, _ => throwError "declaration kinds differ"
  catch e =>
    throwError "{name}: {e.toMessageData}"

private def verifySnapshot (snap : ModuleData) (namespaced : Bool) : MetaM Nat := do
  for i in [:snap.constNames.size] do
    let name := snap.constNames[i]!
    let expected := snap.constants[i]!
    let rawOrig := snap.extraConstNames[i]!
    let sourceProvider : Option Name := if rawOrig.isAnonymous then none else some rawOrig
    compareSnapshotDeclaration name expected sourceProvider namespaced
  return snap.constNames.size

def main (args : List String) : IO Unit := do
  match args with
  | ["--dump", snapFile, isolated] =>
    dumpIsolated snapFile isolated
  | _ =>
    let namespaced := args.head? == some "--namespaced"
    let isolated :: mixed :: expectedModules := if namespaced then args.drop 1 else args
      | throw (IO.userError "usage: CheckEthLibPacketProvider [--namespaced] ISOLATED_PATH MIXED_PATH EXPECTED_MODULE...")
    unless !expectedModules.isEmpty do throw (IO.userError "missing Packet consumer")
    let snapFile : System.FilePath := s!"/tmp/packet-provider-snap-{← IO.monoNanosNow}.olean"
    try
      let leanExe ← IO.appPath
      let out ← IO.Process.output {
        cmd := leanExe.toString
        args := #["--tstack=400000", "-DwarningAsError=true", "--run", current_file_path,
                  "--dump", snapFile.toString, isolated]
      }
      unless out.exitCode == 0 do
        throw (IO.userError s!"packet provider dump failed: {out.stderr}{out.stdout}")
      let (snap, _region) ← readModuleData snapFile
      let actual ← loadAt mixed (expectedModules.map String.toName)
      let (count, _, _) ← (verifySnapshot snap namespaced).toIO
        { fileName := "<EthLib Packet provider>", fileMap := default } { env := actual }
      IO.println s!"PASS isolated EthLib Packet declaration closure ({count} declarations)"
    finally
      try IO.FS.removeFile snapFile catch _ => pure ()
