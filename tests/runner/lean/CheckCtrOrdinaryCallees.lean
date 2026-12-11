import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def loadAt (path : String) (modules : List Name) : IO Environment := do
  initSearchPath (← findSysroot) ((path.splitOn ":").map System.FilePath.mk)
  importModules (modules.map fun module => { module }).toArray {} (loadExts := false)

private def origin (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!

private def verify (ordinary : Environment) (theoremNames : List Name) : MetaM Unit := do
  let mixed ← getEnv
  for root in theoremNames do
    let (_, closure) := ((CollectAxioms.collect root).run ordinary).run {}
    unless closure.visited.contains root do throwError "missing ordinary theorem {root}"
    unless closure.axioms.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
      throwError "forbidden axioms in ordinary theorem {root}"
    for name in closure.visited.toList do
      let some before := ordinary.find? name | throwError "no ordinary declaration {name}"
      let some after := mixed.find? name | throwError "no mixed declaration {name}"
      unless origin ordinary name == origin mixed name do throwError "provider differs for {name}"
      unless before.levelParams == after.levelParams do throwError "levels differ for {name}"
      unless before.type.eqv after.type do throwError "type differs for {name}"
      match before.value? true, after.value? true with
      | some old, some new =>
        unless old.eqv new do throwError "value differs for {name}"
      | none, none => pure ()
      | _, _ => throwError "declaration kind differs for {name}"
    IO.println s!"EXACT CONSUMER CLOSURE PASS {root} {closure.visited.toList.length}"

def main (args : List String) : IO Unit := do
  let ordinary :: mixed :: [] := args | throw (IO.userError "expected ordinary and mixed search paths")
  let modules := [`Equal.Discv5CopyARM64, `Equal.Discv5SendPacketARM64,
    `Equal.Discv5ActionARM64, `Equal.Discv5ZeroARM64]
  let a ← loadAt ordinary modules
  let b ← loadAt mixed modules
  let _ ← (verify a [`ARM64.discv5_copy.equal, `ARM64.discv5_send_packet.equal,
    `ARM64.discv5_action.equal, `ARM64.discv5_zero.equal]).toIO
    { fileName := "<ordinary callee closure>", fileMap := default } { env := b }
