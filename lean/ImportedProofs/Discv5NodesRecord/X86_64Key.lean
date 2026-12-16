import Proofs.Discv5NodesRecordX86_64StageLoad
import Proofs.Discv5NodesRecordEffects
import Proofs.Discv5NodesRecordX86_64StageCalls
import Proofs.Discv5NodesRecordX86_64Stage
import ImportedProofs.Discv5NodesRecord.X86_64Self
import ImportedProofs.Discv5NodesRecord.X86_64Distance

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

open Discv5.OnAddNode (Target)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 4500000 in
theorem Checkpoint.stage_key (proof : Equal Copy.X86_64.requirements)
    (resume : Checkpoint d s u r 74) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (buffer : u.regs.r13 = l.view.base)
    {g : Copy.X86_64.Grants} (valid : canonical (childPC s.rip .copy) = true)
    (load : StageLoad l g s) :
    let c := sendKey l s.rip u
    Copy.X86_64.Entry g c ∧
    ∃ t trace, Replay s.rip (continuation s) u (keyTrace l s.rip) c ∧
      Copy.X86_64.Completed c t trace ∧
      trace.length = Target.x86_64.copySteps 33 ∧
      Checkpoint d s t r 78 ∧ t.regs.r13 = l.view.base ∧
      Unchanged l (reader t) (reader u) ∧ StageEffect l .key (reader u) (reader t) := by
  intro c
  have cursor : Cursor s 74 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_key h.save cursor resume.work buffer resume.sp h.target valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have machine : c.regs.rsp = l.childSP ∧ c.regs.r15 = u.regs.r15 ∧ c.regs.rbp = u.regs.rbp ∧
      c.regs.r12 = u.regs.r12 ∧ c.regs.r13 = u.regs.r13 ∧
      NodeAdd.X86_64.platformState c = NodeAdd.X86_64.platformState u ∧
      c.regs.rdi = (Field.key.dest l).base ∧ c.regs.rsi = (Field.key.source l).base ∧
      c.regs.rdx.toNat = Field.key.width := by
    simp only [c,sendKey,Cpu.setRip,Cpu.push,Cpu.writeMem,Cpu.setReg,Regs.set,
      NodeAdd.X86_64.platformState,Field.key_dest,Field.key_source,true_and]
    exact ⟨link,rfl⟩
  obtain ⟨sp0,w0,q0,r0,b0,ambient0,left,right,len⟩ := machine
  have pushed : Linked l u c (sitePC s.rip 78) := by
    exact congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 78)) link
  have retainedIn : Retained d s c :=
    ⟨fun a out => (pushed.outside v h.target a out.link).trans (resume.retained.cells a out)⟩
  have df : c.flags.df = s.flags.df :=
    congrArg (fun z => z.2.2.2.2.2) ((platform_of_node ambient0).trans resume.platform)
  have entry : Copy.X86_64.Entry g c :=
    stage_access (f := .key) v h load retainedIn df rfl resume.live left right rfl sp0 (pushed.return_pc sp0)
  refine ⟨entry,?_⟩
  change Copy.X86_64.Entry g (sendKey l s.rip u) at entry
  generalize hc : sendKey l s.rip u = child at entry path
  change c = child at hc
  rw [hc] at sp0 w0 q0 r0 b0 ambient0 left right len pushed ⊢
  obtain ⟨t,trace,done,kept,sp,live,steps,frame,data⟩ :=
    stage_run (l := l) (f := .key) (s := child) proof
      left right len entry
  have effect : StageEffect l .key (reader u) (reader t) := by
    refine StageEffect.from_link (z := reader child) v data ?_ frame
    intro a hit
    exact pushed.outside v h.target a (fun overlap =>
      v.workspaceStack a hit ((Layout.stack_partition v).2.1.2 a overlap))
  have unchanged : Unchanged l (reader t) (reader u) := by
    intro a hit
    have fixed : FixedByte l a := hit
    exact (frame a (fixed.field v .key)).trans (pushed.outside v h.target a ((fixed.data v).link v))
  have retained : Retained d s t := by
    refine ⟨fun a out => (frame a ?_).trans
      ((pushed.outside v h.target a out.link).trans (resume.retained.cells a out))⟩
    exact fun hit => out.work ((Field.key.dest_workspace v).2 a hit)
  have restore : t.regs.rsp = l.saved.base := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [sp,sp0,← eq]
    exact BitVec.sub_add_cancel _ _
  refine ⟨t,trace,path,done,steps,⟨resume.ok,effect.resident v resume.ok resume.resident,retained,
    done.2.trans (pushed.return_pc sp0),live,restore,(effect.endpoint v).trans resume.result,
    ?_,?_,?_,?_⟩,?_,unchanged,effect⟩
  · exact (congrArg (fun z => z.regs.r15) kept).trans (w0.trans resume.work)
  · exact (congrArg (fun z => z.regs.rbp) kept).trans (q0.trans resume.request)
  · exact (congrArg (fun z => z.regs.r12) kept).trans (r0.trans resume.lookup)
  · exact (congrArg Crypto.X86_64.platformState kept).trans ((platform_of_node ambient0).trans resume.platform)
  · exact (congrArg (fun z => z.regs.r13) kept).trans (b0.trans buffer)

end Discv5.NodesRecord.X86_64
