import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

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

private def check (a : Environment) (root : Name) (bridge : Bool) : MetaM Unit := do
  let b ← getEnv
  let (_, closure) := ((CollectAxioms.collect root).run a).run {}
  unless closure.visited.contains root do throwError "missing root {root}"
  let (nameMap, exprMap) := if bridge then (translated, translateExpr) else (id, id)
  let (_, candidateClosure) := ((CollectAxioms.collect root).run b).run {}
  let permitted := #[`propext, `Quot.sound, `Classical.choice]
  unless closure.axioms.all permitted.contains && candidateClosure.axioms.all permitted.contains do
    throwError "forbidden axioms for {root}"
  for name in closure.visited.toList do
    let target := nameMap name
    let some old := a.find? name | throwError "missing source {name}"
    let some new := b.find? target | throwError "missing candidate {target}"
    let oldOrigin := origin a name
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
  IO.println s!"PROVIDER CLOSURE PASS {root} {closure.visited.toList.length}"

def main (args : List String) : IO Unit := do
  let [old, mixed, module, root, mode] := args | throw (IO.userError "invalid closure audit arguments")
  unless mode == "exact" || mode == "bridge" do
    throw (IO.userError s!"unknown identity closure audit mode {mode}")
  let mod := module.toName
  let source ← load old [mod]
  let candidate ← load mixed [mod]
  let _ ← (check source root.toName (mode == "bridge")).toIO
    { fileName := "<x86 identity provider closure>", fileMap := default } { env := candidate }
  pure ()
