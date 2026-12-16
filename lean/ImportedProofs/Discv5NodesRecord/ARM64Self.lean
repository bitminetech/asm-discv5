import Proofs.Discv5NodesRecordARM64SelfLoad
import Proofs.Discv5NodesRecordARM64SelfLoan
import Proofs.Discv5NodesRecordARM64DistancePlatform
import Proofs.Discv5NodesRecordARM64Requested
import Proofs.Discv5NodesRecordARM64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeARM64Snapshot
import ImportedProofs.Discv5NodesRecord.ARM64Leaf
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

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}



theorem Checkpoint.equal (proof : Equal Requirements.ByteEqual.ARM64.requirements)
    (resume : Checkpoint d s u r 73)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {id : LogDistance.NodeId}
    (grant : u.mem.canRead (l.workspace.base+8#64) 8 = true)
    (data : u.mem.read64 (l.workspace.base+8#64) = l.state)
    (identity : LogDistance.ARM64.readNodeId (sendEqual l s.pc u).mem l.selfId.base = id)
    (load : SelfLoad l s) :
    let c := sendEqual l s.pc u
    Requirements.ByteEqual.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (equalTrace l s.pc) c ∧
      Requirements.ByteEqual.ARM64.Completed c t trace ∧ trace.length = 229 ∧
      Checkpoint d s t r 79 ∧ t.mem = c.mem ∧
      t.readReg64 .x0 = (if decodedId r = id then 1 else 0) := by
  intro c
  have cursor : Cursor s 73 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_equal h.save cursor resume.work grant data
  have fixed : scanFrame c = scanFrame u := rfl
  have saved : Retained l s c := ⟨resume.retained.cells,resume.retained.perm⟩
  have entry : Requirements.ByteEqual.ARM64.Entry c :=
    equal_access v h load saved resume.reads rfl rfl resume.live resume.sp rfl rfl rfl
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,keep,sp,mem,live,result⟩ :=
    equal_run (l := l) (s := c) proof rfl rfl rfl
      identity resume.resident.pub entry
  have pc : t.pc = sitePC s.pc 79 := done.2
  have next := resume.after_leaf h loan pc live ((equal_fixed keep mem sp).trans fixed)
  exact ⟨t,trace,path,done,steps,next,mem,result⟩

end Discv5.NodesRecord.ARM64
