import Proofs.Discv5NodesRecordX86_64SelfLoad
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



theorem Checkpoint.equal (proof : Equal Requirements.ByteEqual.X86_64.requirements)
    (resume : Checkpoint d s u r 62)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {id : LogDistance.NodeId} {g : Requirements.ByteEqual.X86_64.Authority}
    (data : u.mem.readSize .q (l.workspace.base+8#64) = l.state)
    (valid : canonical (childPC s.rip .equal) = true)
    (identity : LogDistance.X86_64.readNodeId (sendEqual l s.rip u).mem l.selfId.base = id)
    (load : SelfLoad l g s) :
    let c := sendEqual l s.rip u
    Requirements.ByteEqual.X86_64.Entry g c ∧
    ∃ t trace, Replay s.rip (continuation s) u (equalTrace l s.rip) c ∧
      Requirements.ByteEqual.X86_64.Completed c t trace ∧ trace.length = 295 ∧
      Checkpoint d s t r 67 ∧ t.mem = c.mem ∧
      t.regs.rax = (if decodedId r = id then 1 else 0) := by
  intro c
  have cursor : Cursor s 62 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_equal h.save cursor resume.work data resume.sp h.target valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have machine : c.regs.rsp = l.childSP ∧ c.regs.r15 = u.regs.r15 ∧
      c.regs.rbp = u.regs.rbp ∧ c.regs.r12 = u.regs.r12 ∧
      NodeAdd.X86_64.platformState c = NodeAdd.X86_64.platformState u ∧
      c.regs.rdi = l.selfId.base ∧ c.regs.rsi = l.output.base ∧ c.regs.rdx = 32#64 := by
    simp only [c,sendEqual,Cpu.setRip,Cpu.push,Cpu.writeMem,Cpu.setReg,Regs.set,movePC,selfPointer,Flags.add,Flags.fromResult,Layout.selfId,OnAddNode.window,
      NodeAdd.X86_64.platformState,true_and]
    exact ⟨link,rfl⟩
  obtain ⟨sp0,work,req,row,platform,left,right,len⟩ := machine
  have pushed : Linked l u c (sitePC s.rip 67) := by unfold Linked; rw [← link]; rfl
  have pub := (pushed.published (d := d) v h.target resume.ok resume.resident).pub
  have saved : Retained d s c := ⟨fun a out =>
    (pushed.outside v h.target a out.link).trans (resume.retained.cells a out)⟩
  have df : c.flags.df = s.flags.df :=
    congrArg (fun z => z.2.2.2.2.2) ((platform_of_node platform).trans resume.platform)
  have entry : Requirements.ByteEqual.X86_64.Entry g c :=
    equal_access v h load saved rfl (pushed.return_pc sp0) resume.live sp0 df left right
      (by rw [Requirements.ByteEqual.X86_64.count,len]; rfl)
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,keep,stable,sp,mem,live,result⟩ :=
    equal_run (l := l) (s := c) proof left right (by rw [Requirements.ByteEqual.X86_64.count,len]; rfl)
      identity pub entry
  have pc : t.rip = sitePC s.rip 67 := done.2.trans (pushed.return_pc sp0)
  have linkAfter : Linked l u t (sitePC s.rip 67) := mem.trans pushed
  have preserved := equal_fixed stable
  obtain ⟨_,reqAt,rowAt,_,_,workAt⟩ := keep
  have next := resume.after_leaf v h.target pc live (by rw [sp,sp0]) linkAfter
    (workAt.trans work) (reqAt.trans req) (rowAt.trans row) (preserved.trans platform)
  exact ⟨t,trace,path,done,steps,next,mem,result⟩

end Discv5.NodesRecord.X86_64
