import Lean

open Lean

structure Closure where
  names : NameSet := {}
  lines : Array String := #[]

private partial def walk (env : Environment) (n : Name) : StateT Closure IO Unit := do
  let st ← get
  unless st.names.contains n do
    let some c := env.find? n | throw (IO.userError s!"missing constant {n}")
    let (value, constructors) := match c with
      | .defnInfo i => (some i.value, [])
      | .opaqueInfo i => (some i.value, [])
      | .inductInfo i => (none, i.ctors)
      | _ => (none, [])
    let provider := (env.getModuleIdxFor? n).bind fun idx => env.header.moduleNames[idx.toNat]?
    let line := s!"{n}\t{provider.getD .anonymous}\t{hash c.type}\t{value.map hash |>.getD 0}"
    set (⟨st.names.insert n, st.lines.push line⟩ : Closure)
    for name in c.type.getUsedConstants do
      walk env name
    if let some expression := value then
      for name in expression.getUsedConstants do
        walk env name
    for name in constructors do
      walk env name

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "expected at least one root")
  initSearchPath (← findSysroot)
  let modules : Array Import := #[
    { module := `ImportedProofs.Discv5RLPDecode.Supplier },
    { module := `ImportedProofs.Discv5RLPDecode.X86ABI },
    { module := `ImportedProofs.Discv5RLPDecode.RISCV64 }]
  withImportModules modules {} fun env => do
    let check : StateT Closure IO Unit := do
      for root in args do
        walk env root.toName
    let (_, result) ← check.run ({} : Closure)
    for line in result.lines.qsort (· < ·) do
      IO.println line
