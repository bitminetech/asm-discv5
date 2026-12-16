import Proofs.Discv5NodesRecordARM64DistanceLoad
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



theorem Checkpoint.distance (proof : Equal LogDistance.ARM64.requirements)
    (resume : Checkpoint d s u r 61)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {q : Request}
    (identity : LogDistance.ARM64.readNodeId (sendDistance l s.pc u).mem l.request.base = q.responder)
    (request : RequestAt l (sendDistance l s.pc u).mem.read8 q)
    (load : DistanceLoad l s) :
    let c := sendDistance l s.pc u
    LogDistance.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (distanceTrace s.pc) c ∧
      LogDistance.ARM64.Completed c t trace ∧ trace.length ≤ 40 ∧
      Checkpoint d s t r 65 ∧ t.mem = c.mem ∧
      DistanceScan l t.mem.read8 q r (t.readReg64 .x0) := by
  intro c
  have cursor : Cursor s 61 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_distance h.save cursor resume.work resume.request
  have fixed : scanFrame c = scanFrame u := rfl
  have saved : Retained l s c := ⟨resume.retained.cells,resume.retained.perm⟩
  have entry : LogDistance.ARM64.Entry c :=
    distance_access v h load saved resume.reads rfl rfl resume.live resume.sp rfl rfl
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,sp,live,keep,mem,result⟩ :=
    distance_run (l := l) (s := c) proof v rfl rfl
      identity request resume.resident.pub entry
  have pc : t.pc = sitePC s.pc 65 := done.2.1
  have next := resume.after_leaf h loan pc live ((distance_platform keep mem).trans fixed)
  exact ⟨t,trace,path,done,steps,next,mem,result⟩

end Discv5.NodesRecord.ARM64
