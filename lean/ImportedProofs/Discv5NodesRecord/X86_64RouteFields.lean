import ImportedProofs.Discv5NodesRecord.X86_64LookupTrace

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


open Discv5.OnAddNode.X86_64 (atBase)
open Discv5.NodeAdd.X86_64 (enrBase recordBase scratchBase stateBase)

structure RouteFields {l : Layout} (d : Descriptor l) (s t : Cpu)
    (r : ENRDecode.CheckedRecord) : Prop where
  selected : OnAddNode.selected decompressKey verifySignature d.wire = some r
  pc : t.rip = childPC s.rip .addNode
  ret : NodeAdd.X86_64.continuation t = sitePC s.rip 96
  spAt : t.regs.rsp = l.childSP
  scratchAt : scratchBase t = l.workspace.base
  outputAt : enrBase t = l.output.base
  recordAt : recordBase t = l.record.base
  stateAt : stateBase t = l.state
  table : OnAddNode.TableSame (NodeAdd.X86_64.view t) ((reader s).table l.workspace.base)
  raw : OnAddNode.RecordAt (atBase t.mem (recordBase t)) d.wire
  published : OnAddNode.Published (atBase t.mem (enrBase t)) r

theorem Buffered.route_fields (ready : Buffered d s u r 92)
    (v : l.Valid) (header : HeaderEntry l s) (init : Initial l (reader s) q)
    (frame : RoutingFrame l (reader u) (reader s)) :
    RouteFields d s (sendAdd l s.rip u) r := by
  let c := sendAdd l s.rip u
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [header.target] at eq
    rw [ready.sp]
    exact eq
  have pushed : Linked l u c (sitePC s.rip 96) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 96)) link
  have args : c.rip = childPC s.rip .addNode ∧ c.regs.rsp = l.childSP ∧
      scratchBase c = l.workspace.base ∧ enrBase c = l.output.base ∧ recordBase c = l.record.base :=
    ⟨rfl,link,rfl,rfl,rfl⟩
  generalize hc : sendAdd l s.rip u = child
  change c = child at hc
  rw [hc] at pushed args
  obtain ⟨pc,sp,work,output,record⟩ := args
  have prior : DataSame l (reader child) (reader u) :=
    fun a hit => pushed.outside v header.target a (hit.link v)
  have resident := prior.resident v ready.ok ready.resident
  obtain ⟨state,same⟩ := table_preserved (m := reader child) (n := reader s)
    v ((prior.row.routing v).trans frame) init.ptr
  refine ⟨ready.ok,pc,pushed.return_pc sp,sp,work,output,record,?_,?_,?_,?_⟩
  · rw [stateBase,work]
    exact state
  · change OnAddNode.TableSame ((reader child).table (scratchBase child)) _
    rw [work]
    exact same
  · rw [record]
    exact resident.raw
  · rw [output]
    exact resident.pub

end Discv5.NodesRecord.X86_64
