import Proofs.Discv5NodesRecordX86_64DistanceLoad
import Proofs.Discv5NodesRecordX86_64SelfLoan
import Proofs.Discv5NodesRecordX86_64DistancePlatform
import Proofs.Discv5NodesRecordX86_64Requested
import Proofs.Discv5NodesRecordX86_64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeX86_64Snapshot
import ImportedProofs.Discv5NodesRecord.X86_64Leaf
import Proofs.Discv5NodesRecordX86_64Return
import Proofs.Discv5NodesRecordX86_64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}



theorem Checkpoint.distance (proof : Equal LogDistance.X86_64.requirements)
    (resume : Checkpoint d s u r 49)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {q : Request} {g : LogDistance.X86_64.Authority}
    (valid : canonical (childPC s.rip .distance) = true)
    (identity : LogDistance.X86_64.readNodeId (sendDistance l s.rip u).mem l.request.base = q.responder)
    (request : RequestAt l (sendDistance l s.rip u).mem.read q)
    (load : DistanceLoad l g s) :
    let c := sendDistance l s.rip u
    LogDistance.X86_64.Entry g c ∧
    ∃ t trace, Replay s.rip (continuation s) u (distanceTrace l s.rip) c ∧
      LogDistance.X86_64.Completed c t trace ∧ trace.length ≤ 40 ∧
      Checkpoint d s t r 52 ∧ t.mem = c.mem ∧
      DistanceScan l t.mem.read q r t.regs.rax := by
  intro c
  have cursor : Cursor s 49 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_distance h.save cursor resume.work resume.request resume.sp h.target valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have machine : c.regs.rsp = l.childSP ∧ c.regs.r15 = u.regs.r15 ∧
      c.regs.rbp = u.regs.rbp ∧ c.regs.r12 = u.regs.r12 ∧
      NodeAdd.X86_64.platformState c = NodeAdd.X86_64.platformState u ∧
      c.regs.rdi = l.request.base ∧ c.regs.rsi = l.output.base := by
    simp only [c,sendDistance,Cpu.setRip,Cpu.push,Cpu.writeMem,Cpu.setReg,Regs.set,
      NodeAdd.X86_64.platformState,and_true]
    exact link
  obtain ⟨sp0,work,req,row,platform,left,right⟩ := machine
  have pushed : Linked l u c (sitePC s.rip 52) := by unfold Linked; rw [← link]; rfl
  have pub := (pushed.published (d := d) v h.target resume.ok resume.resident).pub
  have saved : Retained d s c := ⟨fun a out =>
    (pushed.outside v h.target a out.link).trans (resume.retained.cells a out)⟩
  have df : c.flags.df = s.flags.df :=
    congrArg (fun z => z.2.2.2.2.2) ((platform_of_node platform).trans resume.platform)
  have entry : LogDistance.X86_64.Entry g c :=
    distance_access v h load saved rfl (pushed.return_pc sp0) resume.live sp0 df left right
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,sp,live,keep,mem,result⟩ :=
    distance_run (l := l) (s := c) proof v left right
      identity request pub entry
  have pc : t.rip = sitePC s.rip 52 := done.2.1.trans (pushed.return_pc sp0)
  have linkAfter : Linked l u t (sitePC s.rip 52) := mem.trans pushed
  have preserved := distance_platform done.1 entry.directionClear
  have workAt := congrArg (fun z => z.regs.r15) keep.symm
  have reqAt := congrArg (fun z => z.regs.rbp) keep.symm
  have rowAt := congrArg (fun z => z.regs.r12) keep.symm
  have next := resume.after_leaf v h.target pc live (by rw [sp,sp0]; rfl) linkAfter
    (workAt.trans work) (reqAt.trans req) (rowAt.trans row) (preserved.trans platform)
  exact ⟨t,trace,path,done,steps,next,mem,result⟩

end Discv5.NodesRecord.X86_64
