import Proofs.Discv5NodesRecordRISCV64DistanceLoad
import Proofs.Discv5NodesRecordRISCV64SelfLoan
import Proofs.Discv5NodesRecordRISCV64DistancePlatform
import Proofs.Discv5NodesRecordRISCV64Requested
import Proofs.Discv5NodesRecordRISCV64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import ImportedProofs.Discv5NodesRecord.RISCV64Leaf
import Proofs.Discv5NodesRecordRISCV64Return
import Proofs.Discv5NodesRecordRISCV64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}



theorem Checkpoint.distance (proof : Equal LogDistance.RISCV64.requirements)
    (resume : Checkpoint d p base s u r 75)
    (v : l.Valid) (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {q : Request}
    (aligned : Sail.BitVec.access (childPC base .distance) 0 = 0#1)
    (identity : LogDistance.RISCV64.readNodeId (view p (sendDistance l base u)) l.request.base = q.responder)
    (request : RequestAt l (view p (sendDistance l base u)).byteAt q)
    (load : DistanceLoad l p s base) :
    let c := sendDistance l base u
    LogDistance.RISCV64.Entry (view p c) c (childPC base .distance) ∧
    ∃ t trace word, BodyReplay base (link s) u (distanceTrace base) c ∧
      LogDistance.RISCV64.Completed (childPC base .distance) c t trace ∧ trace.length ≤ 315 ∧
      Checkpoint d p base s t r 80 ∧ t.mem = c.mem ∧
      t.regs.get? .x10 = some word ∧ DistanceScan l (view p t).byteAt q r word := by
  intro c
  obtain ⟨path,kc⟩ := send_distance (resume.ready h loan) resume.pc resume.work resume.request aligned
  have args : c.regs.get? .x1 = some (sitePC base 80) ∧
      c.regs.get? .x10 = some l.request.base ∧ c.regs.get? .x11 = some l.output.base := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_⟩
    all_goals
      unfold c sendDistance called
      dsimp only
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact advance_value _ _ _ _ (by decide)
  have fixed : scanFrame c = scanFrame u := by
    unfold scanFrame spare c sendDistance called
    dsimp only
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  have left : LogDistance.RISCV64.pointer c = l.request.base := by
    simp [LogDistance.RISCV64.pointer,args.2.1]
  have right : LogDistance.RISCV64.rightPointer c = l.output.base := by
    simp [LogDistance.RISCV64.rightPointer,args.2.2]
  have saved : Retained l p base s c := ⟨resume.retained.cells⟩
  have atCall := after_local resume.live kc (show c.mem = u.mem from rfl)
  have stack : c.regs.get? .x2 = some l.childSP := (congrArg Prod.fst fixed).trans resume.sp
  have entry : LogDistance.RISCV64.Entry (view p c) c (childPC base .distance) :=
    distance_access v h load saved atCall (read_put _ _ _) args.1 stack args.2.1 args.2.2
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,word,done,steps,sp,keep,kept,mem,arg,result⟩ :=
    distance_run (l := l) (s := c) (p := p) proof v left right
      identity request resume.resident.pub entry
  have pc : t.regs.get? .PC = some (sitePC base 80) := by
    simpa [LogDistance.RISCV64.link,args.1] using done.2.1
  have next := resume.after_scan ((distance_platform keep).trans fixed) pc (kc.trans kept) mem
  exact ⟨t,trace,word,path,done,steps,next,mem,arg,result⟩

end Discv5.NodesRecord.RISCV64
