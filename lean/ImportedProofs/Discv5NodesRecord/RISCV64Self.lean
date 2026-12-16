import Proofs.Discv5NodesRecordRISCV64SelfLoad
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



theorem Checkpoint.equal (proof : Equal Requirements.ByteEqual.RISCV64.requirements)
    (resume : Checkpoint d p base s u r 88)
    (v : l.Valid) (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {id : LogDistance.NodeId}
    (grant : WordRead p (put u .nextPC (fallPC base 88)) (l.workspace.base+8#64))
    (data : mappedBytes (view p u) (l.workspace.base+8#64) 8 = l.state)
    (aligned : Sail.BitVec.access (childPC base .equal) 0 = 0#1)
    (identity : LogDistance.RISCV64.readNodeId (view p (sendEqual l base u)) l.selfId.base = id)
    (load : SelfLoad l p s base) :
    let c := sendEqual l base u
    Requirements.ByteEqual.RISCV64.Entry (view p c) c ∧
    ∃ t trace, BodyReplay base (link s) u (equalTrace l base) c ∧
      Requirements.ByteEqual.RISCV64.Completed c t trace ∧ trace.length = 292 ∧
      Checkpoint d p base s t r 95 ∧ t.mem = c.mem ∧
      t.regs.get? .x10 = some (if decodedId r = id then 1 else 0) := by
  intro c
  obtain ⟨path,kc⟩ := send_equal (resume.ready h loan) resume.pc resume.work grant data aligned
  have args : c.regs.get? .x1 = some (sitePC base 95) ∧
      c.regs.get? .x10 = some l.selfId.base ∧ c.regs.get? .x11 = some l.output.base ∧ c.regs.get? .x12 = some 32#64 := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_⟩
    all_goals
      unfold c sendEqual called
      dsimp only
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact advance_value _ _ _ _ (by decide)
  have fixed : scanFrame c = scanFrame u := by
    unfold scanFrame spare c sendEqual called
    dsimp only
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  have left : Model.ByteEqual.RISCV64.left c = l.selfId.base := by
    simp [Model.ByteEqual.RISCV64.left,args.2.1]
  have right : Model.ByteEqual.RISCV64.right c = l.output.base := by
    simp [Model.ByteEqual.RISCV64.right,args.2.2.1]
  have count : Requirements.ByteEqual.RISCV64.count c = 32 := by
    simp [Requirements.ByteEqual.RISCV64.count,Model.ByteEqual.RISCV64.remaining,args.2.2.2]
  have saved : Retained l p base s c := ⟨resume.retained.cells⟩
  have atCall := after_local resume.live kc (show c.mem = u.mem from rfl)
  have stack : c.regs.get? .x2 = some l.childSP := (congrArg Prod.fst fixed).trans resume.sp
  have entry : Requirements.ByteEqual.RISCV64.Entry (view p c) c :=
    equal_access v h load saved atCall (read_put _ _ _) args.1 stack args.2.1 args.2.2.1 args.2.2.2
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,keep,kept,mem,result⟩ :=
    equal_run (l := l) (s := c) (p := p) proof left right count
      identity resume.resident.pub entry
  have pc : t.regs.get? .PC = some (sitePC base 95) := by
    simpa [Model.ByteEqual.RISCV64.link,args.1] using done.2
  have next := resume.after_scan ((equal_fixed keep).trans fixed) pc (kc.trans kept) mem
  exact ⟨t,trace,path,done,steps,next,mem,result⟩

end Discv5.NodesRecord.RISCV64
