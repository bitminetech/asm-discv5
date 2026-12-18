import Reference.Discv5OnHandshake

namespace Discv5.OnHandshake

/-- Distinguish the two calls which concatenate the node IDs. -/
inductive Port where
  | probe | decode | equal | node | verify | sender | recipient
  | derive | openMessage | put | add | dispatch
  deriving DecidableEq, Repr

/-- Persistent arguments held in preserved registers across child calls.
    The key and challenge addresses become meaningful only after selection. -/
structure Pointers where
  work : Word
  state : Word
  slot : Word
  key : Word
  flag : Word

def Port.arguments (p : Pointers) : Port → List Word
  | .probe => [p.work,p.work+176,p.work+32,0]
  | .decode => [p.work+336,p.work+13536,p.work+2264]
  | .equal => [p.work+2264,p.work+176,32]
  | .node => [p.work,p.work+176]
  | .verify => [p.key,p.slot+72,p.work+136,p.state+72,p.work+11016]
  | .sender => [p.work+11024,p.work+176,32]
  | .recipient => [p.work+11056,p.state+72,32]
  | .derive => [p.state,p.work+296,p.slot+72,p.work+11024,p.work+13064]
  | .openMessage => [p.work+136,p.work+13064,p.work+8080,p.work+5472]
  | .put => [p.work,p.work+176,p.work+32,p.work+13080,p.work+13064]
  | .add => [p.work,p.work+2264,p.work+336]
  | .dispatch => [p.work]

end Discv5.OnHandshake
