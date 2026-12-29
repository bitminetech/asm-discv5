import Lean.Elab.Term
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta Elab Term

elab "current_file_path" : term => do
  return mkStrLit (← getFileName)

private def load (path : String) (modules : List Name) : IO Environment := do
  initSearchPath (← findSysroot) ((path.splitOn ":").map System.FilePath.mk)
  importModules (modules.map fun module => { module }).toArray {} (loadExts := false)

private def origin (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun ix => env.header.moduleNames[ix.toNat]!

private def removePrefix (prefixName name : Name) : Name :=
  if prefixName == name then .anonymous
  else match name with
    | .anonymous => .anonymous
    | .str p s => .str (removePrefix prefixName p) s
    | .num p n => .num (removePrefix prefixName p) n

private def decoderPrefix := Name.num `_private.Models.X86SHA256Decode 0
private def compatProvider := `ImportedProofs.Discv5HashX86_64.ObservationCompatibility

private def roots := [`Crypto.X86_64.byte, `Crypto.X86_64.immediate,
  `Crypto.X86_64.Fields, `Crypto.X86_64.fields]

private def bridgeProvider := `Proofs.Discv5IDVerifyX86DecoderBridge

private def compatPrefix := Name.num (Name.append `_private compatProvider) 0

private def oldPrivateForm := Name.append (Name.num `_private.Proofs.X86_64.Observations 0) `Crypto.X86_64.form

private def translated (name : Name) : Name :=
  if name == oldPrivateForm then
    `Crypto.X86_64.form
  else if oldPrivateForm.isPrefixOf name then
    Name.append `Crypto.X86_64.operandAccess (removePrefix oldPrivateForm name)
  else if (`Crypto.X86_64.form).isPrefixOf name && name != `Crypto.X86_64.form then
    Name.append `Crypto.X86_64.operandAccess (removePrefix `Crypto.X86_64.form name)
  else if compatPrefix.isPrefixOf name then
    let plain := removePrefix compatPrefix name
    if (`Crypto.X86_64.reg).isPrefixOf plain then Name.append decoderPrefix plain else name
  else if decoderPrefix.isPrefixOf name then
    let plain := removePrefix decoderPrefix name
    if roots.any (·.isPrefixOf plain) then plain else name
  else name

private partial def translateExpr (expr : Expr) : Expr := expr.replace fun part =>
  match part with
  | .const name levels =>
    let name' := translated name
    if name == name' then none else some (.const name' levels)
  | .proj name index arg =>
    let name' := translated name
    if name == name' then none else some (.proj name' index (translateExpr arg))
  | _ => none

private def dumpSource (snapFile : System.FilePath) (oldPath : String) (mod root : Name) : IO Unit := do
  let a ← load oldPath [mod]
  let (_, closure) := ((CollectAxioms.collect root).run a).run {}
  unless closure.visited.contains root do
    throw (IO.userError s!"missing root {root}")
  let permitted := #[`propext, `Quot.sound, `Classical.choice]
  unless closure.axioms.all permitted.contains do
    throw (IO.userError s!"forbidden axioms for {root}")
  let visited := closure.visited.toList
  let mut names : Array Name := Array.mkEmpty visited.length
  let mut infos : Array ConstantInfo := Array.mkEmpty visited.length
  let mut origins : Array Name := Array.mkEmpty visited.length
  for name in visited do
    let some old := a.find? name | throw (IO.userError s!"missing source {name}")
    names := names.push name
    infos := infos.push old
    origins := origins.push ((origin a name).getD .anonymous)
  saveModuleData snapFile `IdentityProviderSnapshot {
    isModule := false
    imports := #[]
    constNames := names
    constants := infos
    extraConstNames := origins
    entries := #[]
  }

private def checkSnapshot (snap : ModuleData) (root : Name) (bridge : Bool) : MetaM Unit := do
  let b ← getEnv
  let (nameMap, exprMap) := if bridge then (translated, translateExpr) else (id, id)
  let (_, candidateClosure) := ((CollectAxioms.collect root).run b).run {}
  let permitted := #[`propext, `Quot.sound, `Classical.choice]
  unless candidateClosure.axioms.all permitted.contains do
    throwError "forbidden axioms for {root}"
  for i in [:snap.constNames.size] do
    let name := snap.constNames[i]!
    let old := snap.constants[i]!
    let rawOrig := snap.extraConstNames[i]!
    let oldOrigin : Option Name := if rawOrig.isAnonymous then none else some rawOrig
    let target := nameMap name
    let some new := b.find? target | throwError "missing candidate {target}"
    let permittedOrigin :=
      if bridge && [`StateT.pure.eq_1, `StateT.bind.eq_1].contains name && oldOrigin == some `ImportedProofs.Discv5HashX86_64.Image then
        some bridgeProvider
      else if bridge && oldOrigin == some compatProvider then
        if (`Crypto.X86_64.form).isPrefixOf name then some `Proofs.X86_64.Observations
        else if roots.any (·.isPrefixOf name) || compatPrefix.isPrefixOf name then some `Models.X86SHA256Decode
        else oldOrigin
      else oldOrigin
    unless permittedOrigin == origin b target do
      throwError "provider differs for {name}: {oldOrigin} vs {origin b target}"
    unless old.levelParams == new.levelParams do throwError "universe parameters differ for {name}"
    unless (exprMap old.type).eqv new.type do throwError "type differs for {name}"
    match old.value? true, new.value? true with
    | some before, some after =>
      unless (exprMap before).eqv after do
        let bridged := bridge && (roots.contains name || roots.contains target)
        unless bridged do
          throwError "value differs for {name}"
        unless (← withTransparency .all (isDefEq (exprMap before) after)) do
          throwError "value differs for {name}"
        IO.println s!"Kernel conversion checked for {name}"
    | none, none => pure ()
    | _, _ => throwError "kind differs for {name}"
  IO.println s!"PROVIDER CLOSURE PASS {root} {snap.constNames.size}"

def main (args : List String) : IO Unit := do
  match args with
  | ["--dump", snapFile, old, module, root] =>
    dumpSource snapFile old module.toName root.toName
  | [old, mixed, module, root, mode] =>
    unless mode == "exact" || mode == "bridge" do
      throw (IO.userError s!"unknown identity closure audit mode {mode}")
    let snapFile : System.FilePath := s!"/tmp/id-provider-snap-{← IO.monoNanosNow}.olean"
    try
      let leanExe ← IO.appPath
      let out ← IO.Process.output {
        cmd := leanExe.toString
        args := #["--tstack=400000", "-DwarningAsError=true", "--run", current_file_path,
                  "--dump", snapFile.toString, old, module, root]
      }
      unless out.exitCode == 0 do
        throw (IO.userError s!"identity source dump failed: {out.stderr}{out.stdout}")
      let (snap, _region) ← readModuleData snapFile
      let candidate ← load mixed [module.toName]
      let _ ← (checkSnapshot snap root.toName (mode == "bridge")).toIO
        { fileName := "<x86 identity provider closure>", fileMap := default } { env := candidate }
      pure ()
    finally
      try IO.FS.removeFile snapFile catch _ => pure ()
  | _ => throw (IO.userError "invalid closure audit arguments")
