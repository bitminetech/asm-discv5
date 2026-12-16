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
theorem Checkpoint.stage_identifier (proof : Equal Copy.X86_64.requirements)
    (resume : Checkpoint d s u r 69) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {g : Copy.X86_64.Grants} (valid : canonical (childPC s.rip .copy) = true)
    (entry : Copy.X86_64.Entry g (sendIdentifier l s.rip u)) :
    let c := sendIdentifier l s.rip u
    ∃ t trace, Replay s.rip (continuation s) u (identifierTrace l s.rip) c ∧
      Copy.X86_64.Completed c t trace ∧
      trace.length = Target.x86_64.copySteps 32 ∧
      Checkpoint d s t r 74 ∧ t.regs.r13 = l.view.base ∧
      StageEffect l .identifier (reader u) (reader t) := by
  intro c
  have cursor : Cursor s 69 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_identifier h.save cursor resume.work resume.sp h.target valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have sp0 : c.regs.rsp = l.childSP := link
  have pushed : Linked l u c (sitePC s.rip 74) := by unfold Linked; rw [← link]; rfl
  obtain ⟨t,trace,done,kept,sp,live,steps,frame,data⟩ :=
    stage_run (l := l) (f := .identifier) (s := c) proof
      (Field.id_dest l).symm (Field.id_source l).symm rfl entry
  have effect : StageEffect l .identifier (reader u) (reader t) := by
    refine StageEffect.from_link (z := reader c) v data ?_ frame
    intro a hit
    exact pushed.outside v h.target a (fun overlap =>
      v.workspaceStack a hit ((Layout.stack_partition v).2.1.2 a overlap))
  have retained : Retained d s t := by
    refine ⟨fun a out => (frame a ?_).trans
      ((pushed.outside v h.target a out.link).trans (resume.retained.cells a out))⟩
    exact fun hit => out.work ((Field.identifier.dest_workspace v).2 a hit)
  have restore : t.regs.rsp = l.saved.base := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [sp,sp0,← eq]
    exact BitVec.sub_add_cancel _ _
  refine ⟨t,trace,path,done,steps,⟨resume.ok,effect.resident v resume.ok resume.resident,retained,
    done.2.trans (pushed.return_pc sp0),live,restore,(effect.endpoint v).trans resume.result,
    ?_,?_,?_,?_⟩,?_,effect⟩
  · exact (congrArg (fun z => z.regs.r15) kept).trans resume.work
  · exact (congrArg (fun z => z.regs.rbp) kept).trans resume.request
  · exact (congrArg (fun z => z.regs.r12) kept).trans resume.lookup
  · exact (congrArg Crypto.X86_64.platformState kept).trans resume.platform
  · exact (congrArg (fun z => z.regs.r13) kept)

end Discv5.NodesRecord.X86_64
