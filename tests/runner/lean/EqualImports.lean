import Lean.Elab.Import

open Lean

/-- Read the imports of the proof sources from the pinned checkout. This
parses only the header and does not compile or initialize a proof module. -/
def main (paths : List String) : IO Unit := do
  let (grouped, files) := match paths with
    | "--grouped" :: rest => (true, rest)
    | _ => (false, paths)
  for path in files do
    let (modules, _, messages) ← Lean.Elab.parseImports (← IO.FS.readFile path) (some path)
    if messages.hasErrors then
      throw (IO.userError s!"could not parse the pinned proof imports in {path}")
    if grouped then
      IO.println s!"FILE\t{path}"
    for dependency in modules do
      IO.println dependency.module
