import ImportedProofs.Discv5NodesRecord.X86_64RoutingTrace

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


/-- Both runs have valid entry frames. The only state shared between them
    is the public routing information, lookup keys and queue usage. -/
structure Comparison (l : Layout) (s t : Cpu) (q : Request) : Prop where
  valid : l.Valid
  left : HeaderEntry l s
  right : HeaderEntry l t
  pc : s.rip = t.rip
  initial : Initial l (reader s) q
  other : Initial l (reader t) q
  table : OnAddNode.X86_64.PublicTable ((reader s).table l.workspace.base) ((reader t).table l.workspace.base)
  rows : ∀ i, l.lookupIndex = some i → RowPublic l (reader s) (reader t)
  used : usedAt l (reader s) = usedAt l (reader t)

variable {v y z : Cpu} {w : WriteLoad d s} {w' : WriteLoad d t}

theorem Comparison.local_id (same : Comparison l s t q) :
    (inputAt l (reader s) q).table.localId = (inputAt l (reader t) q).table.localId :=
  same.table.localId

theorem ForwardRun.trace {ha hb : ForwardHistory}
    (same : Comparison l s t q)
    (sp : u.regs.rsp = v.regs.rsp)
    (fa : Forward (inputAt l (reader s) q) r) (fb : Forward (inputAt l (reader t) q) r)
    (a : ForwardRun r w u ha y) (b : ForwardRun r w' v hb z) : ha = hb := by
  obtain ⟨id,key⟩ := ForwardRun.stage_trace same.pc sp a b
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,la,ta⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,lb,tb⟩ := b
  have lookup := Selection.trace same.valid same.left same.right same.pc same.initial same.other same.local_id
    same.rows same.used la lb
  have first := la.settled same.valid same.left same.initial fa
  have second := lb.settled same.valid same.right same.other fb
  have left := first.next.route_fields same.valid same.left same.initial first.frame
  have right := second.next.route_fields same.valid same.right same.other second.frame
  obtain ⟨_,ea,_,da,_⟩ := ta
  obtain ⟨_,eb,_,db,_⟩ := tb
  have nodes := routing_trace left right ea eb same.pc same.table da db
  cases ha
  cases hb
  simp only at id key lookup nodes
  rw [id,key,lookup,nodes]

end Discv5.NodesRecord.X86_64
