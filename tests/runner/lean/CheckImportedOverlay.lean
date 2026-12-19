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

private def decoderName (name : Name) : Name :=
  let roots := [`Crypto.X86_64.byte, `Crypto.X86_64.immediate,
    `Crypto.X86_64.Fields, `Crypto.X86_64.fields]
  if roots.any (·.isPrefixOf name) then
    Name.append (Name.num `_private.Models.X86SHA256Decode 0) name
  else name

private partial def decoderExpr (e : Expr) : Expr :=
  e.replace fun part =>
    match part with
    | .const name lvls =>
      let renamed := decoderName name
      if renamed == name then none else some (.const renamed lvls)
    | .proj name index arg =>
      let renamed := decoderName name
      if renamed == name then none else some (.proj renamed index (decoderExpr arg))
    | _ => none

private partial def compareDeclaration (source : Environment) (name : Name) (rename : Bool := false) : MetaM Unit := do
  let actual ← getEnv
  let some before := source.find? name
    | throwError "missing source declaration {name}"
  let translated := if rename then decoderName name else name
  let mapExpr := if rename then decoderExpr else id
  let some after := actual.find? translated
    | throwError "missing mixed declaration {name}"
  if rename && name == `Crypto.X86_64.form then
    unless source.getModuleIdxFor? name == source.getModuleIdx? `Proofs.X86_64.Observations &&
        actual.getModuleIdxFor? name ==
          actual.getModuleIdx? `ImportedProofs.Discv5HashX86_64.ObservationCompatibility do
      throwError "unexpected observation provider {name}"
  if translated != name then
    unless source.getModuleIdxFor? name == source.getModuleIdx? `Models.X86SHA256Decode &&
        actual.getModuleIdxFor? translated == actual.getModuleIdx? `Models.X86SHA256Decode do
      throwError "unexpected decoder provider {name}"
    unless actual.getModuleIdxFor? name == actual.getModuleIdx? `ImportedProofs.Discv5HashX86_64.ObservationCompatibility do
      throwError "unexpected public compatibility provider {name}"
    compareDeclaration source name false
  unless before.levelParams == after.levelParams do
    throwError "universe parameters differ for {name}"
  unless ← expressionAgrees (mapExpr before.type) (mapExpr after.type) do
    throwError "type differs for {name}"
  match before.value? true, after.value? true with
  | some b, some a =>
    unless ← expressionAgrees (mapExpr b) (mapExpr a) do throwError "value differs for {name}"
  | none, none => pure ()
  | _, _ => throwError "declaration kind differs for {name}"

private def checkModule (source : Environment) (module : Name) : MetaM Nat := do
  let some provider := source.getModuleIdx? module
    | throwError "no module {module}"
  let names := source.constants.map₁.toList.filterMap fun (name, _) =>
    if source.getModuleIdxFor? name == some provider then some name else none
  for name in names do compareDeclaration source name
  pure names.length

private def checkClosure (source : Environment) (theoremName : Name) (rename : Bool := false) : MetaM Nat := do
  let (_, closure) := ((CollectAxioms.collect theoremName).run source).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := closure.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "imported theorem uses forbidden axioms {forbidden}"
  let names := closure.visited.toList
  for name in names do compareDeclaration source name rename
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
  let renamed := module == `Proofs.Keccak256.X86Equal
  let count ← checkClosure source theoremName renamed
  if renamed then
    for lower in [`Crypto.Keccak256.X86_64.native_call_from_grants,
      `Crypto.Keccak256.X86_64.decoded_call_matches, `Crypto.Keccak256.X86_64.call_granted,
      `Crypto.Keccak256.X86_64.AddressPath.schedule] do
      let n ← checkClosure source lower true
      IO.println s!"EXACT ADAPTER DEPENDENCY {lower} {n}"
  return count

private def checkLinkedTheorem (source : Environment) (module theoremName : Name) :
    MetaM Nat := do
  let actual ← getEnv
  let some provider := source.getModuleIdx? module
    | throwError "missing upstream module {module}"
  let some (.thmInfo _) := source.find? theoremName
    | throwError "missing upstream theorem {theoremName}"
  unless source.getModuleIdxFor? theoremName == some provider &&
      actual.getModuleIdx? module == actual.getModuleIdxFor? theoremName do
    throwError "wrong declaration provider for {theoremName}"
  checkClosure source theoremName

/-- Both pinned implementations of ofBE are checked against the identical
    fold theorem above the implementation boundary. Audit the entire closure
    in each environment, then compare every dependency visible to the caller
    down to those two declarations. -/
private def checkCtrAdapter (source : Environment) (provider leaf : Name) : MetaM Nat := do
  let actual ← getEnv
  let original ← withEnv source (checkLinkedTheorem source provider leaf)
  let _ ← checkLinkedTheorem actual provider leaf
  let decoder := `EthLib.Base.ByteOrder.ofBE
  let fold := `EthLib.Base.ByteOrder.ofBE_eq_foldl
  let byteOrder := `EthLib.Base.ByteOrder
  for symbol in [decoder, fold] do
    let some before := source.find? symbol | throwError "missing original {symbol}"
    let some after := actual.find? symbol | throwError "missing local {symbol}"
    unless source.getModuleIdxFor? symbol == source.getModuleIdx? byteOrder &&
        actual.getModuleIdxFor? symbol == actual.getModuleIdx? byteOrder &&
        before.type.eqv after.type do
      throwError "unexpected byte-order interface for {symbol}"
  let boundary : NameSet := ({} : NameSet).insert decoder |>.insert fold
  let visible (env : Environment) :=
    (((CollectAxioms.collect leaf).run env).run {visited := boundary}).2.visited
  let left := visible source
  let right := visible actual
  for name in left.toList do
    unless right.contains name do throwError "missing CTR dependency {name}"
    unless boundary.contains name do compareDeclaration source name
  for name in right.toList do
    unless left.contains name do throwError "unexpected CTR dependency {name}"
  return original

def main (args : List String) : IO Unit := do
  let discv :: crypto :: mixed :: module :: theoremName :: requirements :: expectedModules := args
    | throw (IO.userError "usage: CheckImportedOverlay LOCAL_PATH UPSTREAM_PATH MIXED_PATH MODULE THEOREM REQUIREMENTS EXPECTED...")
  unless !expectedModules.isEmpty do throw (IO.userError "missing imported-proof consumers")
  let localEnv ← atPath discv [`Proofs.Baseline]
  let localBytes ← atPath discv [`EthLib.Base.Bytes]
  let riscv := module.toName == `Proofs.RISCV64.ModeledBaseline
  let riscvKeccak := module.toName == `Proofs.Keccak256.RISCV64Equal
  let riscvGCM := module.toName == `Proofs.AES128GCMAD.RISCVEqual
  let riscvCTR := module.toName == `Proofs.AES128CTR.RISCV64WrapperBaseline
  -- Both packet consumers use the supplier's ByteOrder module. Compare the
  -- complete upstream AES closure, including the byte decoder, in that provider.
  let packetOpen := riscvGCM && (expectedModules == ["Requirements.Discv5OnMessagePacketRISCV64"] ||
    expectedModules == ["Requirements.Discv5OnHandshakeRISCV64"])
  let exactPacket := packetOpen || (riscvCTR && expectedModules == ["Requirements.Discv5PacketEncodeRISCV64"])
  let riscvAES := (riscvGCM || riscvCTR) && !exactPacket
  let localByteOrder ← if riscvKeccak || riscvAES then
    some <$> atPath discv [`EthLib.Base.ByteOrder]
  else pure none
  let imported := if riscv then [module.toName, `Proofs.Reference] else [module.toName]
  let upstream ← atPath crypto imported
  let copy ← if module.toName == `Proofs.Keccak256.ARM64Equal ||
      module.toName == `Proofs.AES128GCMAD.ARMEqual then
    some <$> atPath discv [`Equal.Discv5CopyARM64]
  else if riscv || riscvKeccak || riscvAES || exactPacket then
    some <$> atPath discv [`Equal.Discv5CopyRISCV64]
  else
    pure none
  let modules := if riscv || packetOpen then imported ++ expectedModules.map String.toName else expectedModules.map String.toName
  let combined ← atPath mixed modules
  let counts ← (do
    let a ← checkModule localEnv `Proofs.Baseline
    let b ← checkModule localBytes `EthLib.Base.Bytes
    let c ← checkModule upstream `Proofs.Baseline
    let d ← checkModule upstream `EthLib.Base.Bytes
    let byteOrder ← match localByteOrder with
      | some original => pure [← checkModule original `EthLib.Base.ByteOrder]
      | none => pure []
    let declarations ← if riscvAES then do
      -- The board theorem is checked in its original provider. The Linux User
      -- adapter is kernel-replayed with the discv5 byte-order implementation.
      let moduleName := `EthLib.Base.ByteOrder
      let fold := `EthLib.Base.ByteOrder.ofBE_eq_foldl
      let encoding := `EthLib.Base.ByteOrder.toBE
      let actual ← getEnv
      for symbol in [fold, encoding] do
        unless upstream.getModuleIdxFor? symbol == upstream.getModuleIdx? moduleName &&
            actual.getModuleIdxFor? symbol == actual.getModuleIdx? moduleName do
          throwError "unexpected byte-order provider for {symbol}"
      let some (.thmInfo upstreamFold) := upstream.find? fold
        | throwError "missing upstream byte-order fold theorem"
      let some (.thmInfo localFold) := actual.find? fold
        | throwError "missing local byte-order fold theorem"
      unless upstreamFold.type.eqv localFold.type do
        throwError "byte-order fold statements differ"
      compareDeclaration upstream encoding
      let _ ← checkClosure actual fold
      withEnv upstream do
        let _ ← checkClosure upstream fold
        checkImportedTheorem upstream module.toName theoremName.toName requirements.toName
    else checkImportedTheorem upstream module.toName theoremName.toName requirements.toName
    let copyDeclarations ← match copy with
      | none => pure 0
      | some original =>
        checkClosure original (if riscv || riscvKeccak || riscvAES || exactPacket then `RISCV64.discv5_copy.equal else `ARM64.discv5_copy.equal)
    let riscvDeclarations ← if riscv then do
      let leaf := `Crypto.RISCV64.SailPort.sha_call_path
      let (_, closure) := ((CollectAxioms.collect theoremName.toName).run upstream).run {}
      unless closure.visited.contains leaf do
        throwError "the independently checked SHA-256 root does not depend on its call theorem"
      let call ← checkLinkedTheorem upstream `Proofs.RISCV64.SailCall leaf
      let digest ← checkLinkedTheorem upstream `Proofs.Reference `Crypto.Reference.sha256_matches_fips
      pure [call, digest]
    else pure []
    let ctrDeclarations ← if riscvCTR then do
      let (_, closure) := ((CollectAxioms.collect theoremName.toName).run upstream).run {}
      let roots := [
        (`Proofs.AES128CTR.RISCV64WrapperGeometry, `Crypto.AES128CTR.RISCV64.wrapper_success_access_of_regions),
        (`Proofs.AES128CTR.RISCV64WrapperReplay, `Crypto.AES128CTR.RISCV64.wrapper_success_replay_of_regions),
        (`Proofs.AES128CTR.RISCV64WrapperSuccessReplay, `Crypto.AES128CTR.RISCV64.wrapper_success_public_trace)]
      roots.mapM fun (provider, leaf) => do
        unless closure.visited.contains leaf do
          throwError "the checked AES-CTR root does not depend on {leaf}"
        if exactPacket then checkLinkedTheorem upstream provider leaf
        else checkCtrAdapter upstream provider leaf
    else pure []
    let keccakDeclarations ← if riscvKeccak then do
      let lower := `Crypto.Keccak256.RISCV64.native_call_from_permissions
      let publicTrace := `Crypto.Keccak256.RISCV64.call_public
      let (_, closure) := ((CollectAxioms.collect theoremName.toName).run upstream).run {}
      unless closure.visited.contains lower && closure.visited.contains publicTrace do
        throwError "the independently checked Keccak root does not depend on its caller and public trace theorems"
      let call ← checkLinkedTheorem upstream `Proofs.Keccak256.RISCV64Native lower
      let trace ← checkLinkedTheorem upstream `Proofs.Keccak256.RISCV64Public publicTrace
      IO.println s!"EXACT ADAPTER DEPENDENCY {lower} {call}"
      IO.println s!"EXACT ADAPTER DEPENDENCY {publicTrace} {trace}"
      pure [call, trace]
    else pure []
    return [a, b, c, d, declarations, copyDeclarations] ++ riscvDeclarations ++ keccakDeclarations ++ ctrDeclarations ++ byteOrder : MetaM (List Nat)).toIO {fileName := "CheckImportedOverlay", fileMap := default} {env := combined}
  IO.println s!"IMPORTED DECLARATIONS PASS {theoremName} {counts.1}"
