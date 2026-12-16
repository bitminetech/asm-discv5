import ImportedProofs.Discv5NodesRecord.RISCV64RoutingTrace

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


/-- Both runs have valid entry frames. The only state shared between them
    is the public routing information, lookup keys and queue usage. -/
structure Comparison (l : Layout) (p : Placement) (base : Address) (s t : Machine) (q : Request) : Prop where
  valid : l.Valid
  left : HeaderEntry l p s base
  right : HeaderEntry l p t base
  initial : Initial l (reader p s) q
  other : Initial l (reader p t) q
  table : OnAddNode.RISCV64.PublicTable ((reader p s).table l.workspace.base) ((reader p t).table l.workspace.base)
  rows : ∀ i, l.lookupIndex = some i → RowPublic l (reader p s) (reader p t)
  used : usedAt l (reader p s) = usedAt l (reader p t)

variable {v y z : Machine} {w : WriteLoad d p base s} {w' : WriteLoad d p base t}

theorem Comparison.local_id (same : Comparison l p base s t q) :
    (inputAt l (reader p s) q).table.localId = (inputAt l (reader p t) q).table.localId :=
  same.table.localId

theorem ForwardRun.trace {ha hb : ForwardHistory}
    (same : Comparison l p base s t q)
    (sp : u.regs.get? .x2 = v.regs.get? .x2)
    (fa : Forward (inputAt l (reader p s) q) r) (fb : Forward (inputAt l (reader p t) q) r)
    (a : ForwardRun r w u ha y) (b : ForwardRun r w' v hb z) : ha = hb := by
  obtain ⟨id,key⟩ := ForwardRun.stage_trace sp a b
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,la,ta⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,lb,tb⟩ := b
  have lookup := Selection.trace same.valid same.initial same.other same.local_id
    same.rows same.used la lb
  have first := la.settled same.valid same.left same.initial fa
  have second := lb.settled same.valid same.right same.other fb
  have left := first.next.route_fields same.valid same.initial first.frame
  have right := second.next.route_fields same.valid same.other second.frame
  obtain ⟨_,ea,_,da,_⟩ := ta
  obtain ⟨_,eb,_,db,_⟩ := tb
  have nodes := routing_trace left right ea eb same.table da db
  cases ha
  cases hb
  simp only at id key lookup nodes
  rw [id,key,lookup,nodes]

end Discv5.NodesRecord.RISCV64
