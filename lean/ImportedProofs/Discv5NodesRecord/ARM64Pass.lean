import ImportedProofs.Discv5NodesRecord.ARM64StageBytes
import Proofs.Discv5NodesRecordARM64Reads
import Proofs.Discv5NodesRecordFixed
import Proofs.Discv5OnAddNodeARM64Snapshot
import ImportedProofs.Discv5NodesRecord.ARM64Reject
import Proofs.Discv5NodesRecordARM64Return
import Proofs.Discv5NodesRecordARM64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

structure EndpointSite {l : Layout} (desc : Descriptor l) (s t : State)
    (r : ENRDecode.CheckedRecord) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  staging : StageBytes desc s t.mem
  raw : RecordAt (recordView l t.mem.read8) desc.wire
  pub : Published (atBase t.mem l.output.base) r
  retained : Retained l s t
  pc : t.pc = childPC s.pc .endpoint
  ret : t.readReg64 .lr = sitePC s.pc 55
  live : t.status = .Running
  sp : t.sp = l.childSP
  src : t.readReg64 .x0 = l.output.base
  dst : t.readReg64 .x1 = l.endpointBuffer.base
  work : t.readReg64 (.gpr 28) = l.workspace.base
  request : t.readReg64 (.gpr 20) = l.request.base
  lookup : t.readReg64 (.gpr 21) = l.lookup
  platform : NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s
  fixed : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  reads : Reads s.mem t.mem

open Discv5.OnAddNode.ARM64 (reader)

theorem DecodeResume.pass (resume : DecodeResume d s u) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (stage : StageBytes d s u.mem) (zero : u.readReg64 .x0 = 0#64) :
    ∃ t r, Replay s.pc (continuation s) u (selectTrace s.pc ++ endpointTrace s.pc) t ∧
      DataSame l (reader t) (reader u) ∧ EndpointSite d s t r := by
  have keep := resume.retained v
  let a := selectedStatus s.pc u
  let t := sendEndpoint l s.pc a
  obtain ⟨r,ok,pub⟩ := resume.result.admit zero
  have cursor : Cursor s 49 u := ⟨resume.pc,resume.live,keep.image h loan⟩
  obtain ⟨path,next⟩ := select_run h.save cursor
  have atSite : statusTarget (u.readReg64 .x0) = 50 := if_pos zero
  rw [atSite] at next
  have call := send_endpoint h.save next resume.work
  refine ⟨t,r,path.append call,fun _ _ => rfl,ok,stage,resume.bytes,pub,⟨keep.cells,keep.perm⟩,rfl,rfl,resume.live,
    resume.sp,rfl,?_,resume.work,resume.request,resume.lookup,resume.platform,resume.x18,Reads.grants keep.perm resume.eager⟩
  rw [Layout.endpoint_base]
  rfl
end Discv5.NodesRecord.ARM64
