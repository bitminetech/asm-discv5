import Proofs.Discv5NodesRecordARM64StageLoad
import Proofs.Discv5NodesRecordEffects
import Proofs.Discv5NodesRecordARM64StageCalls
import Proofs.Discv5NodesRecordARM64Stage
import ImportedProofs.Discv5NodesRecord.ARM64Self
import ImportedProofs.Discv5NodesRecord.ARM64Distance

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

open Discv5.OnAddNode (Target)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 4500000 in
theorem Checkpoint.stage_key (proof : Equal Copy.ARM64.requirements)
    (resume : Checkpoint d s u r 87) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (buffer : u.readReg64 (.gpr 22) = l.view.base)
    (load : StageLoad l s) :
    let c := sendKey l s.pc u
    Copy.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (keyTrace s.pc) c ∧
      Copy.ARM64.Completed c t trace ∧
      trace.length = Target.arm64.copySteps 33 ∧
      Checkpoint d s t r 92 ∧ t.readReg64 (.gpr 22) = l.view.base ∧
      Unchanged l (reader t) (reader u) ∧ StageEffect l .key (reader u) (reader t) := by
  intro c
  have cursor : Cursor s 87 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_key h.save cursor resume.work buffer
  have keep : Retained l s c := ⟨resume.retained.cells,resume.retained.perm⟩
  have entry : Copy.ARM64.Entry c :=
    stage_access (f := .key) v h load keep resume.reads rfl resume.live
      (Field.key_dest l).symm (Field.key_source l).symm rfl resume.sp rfl
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,kept,steps,frame,perm,data⟩ :=
    stage_run (l := l) (f := .key) (s := c) proof v
      (Field.key_dest l).symm (Field.key_source l).symm rfl entry
  have effect : StageEffect l .key (reader u) (reader t) := by
    refine ⟨data,?_⟩
    intro a _ out
    change t.mem.read8 a = c.mem.read8 a
    rw [Memory.read8,Memory.read8,frame a out]
  have unchanged : Unchanged l (reader t) (reader u) := by
    intro a hit
    have fixed : FixedByte l a := hit
    change t.mem.read8 a = c.mem.read8 a
    rw [Memory.read8,Memory.read8,frame a (fixed.field v .key)]
  have retained : Retained l s t := by
    refine ⟨fun a out => (frame a ?_).trans (resume.retained.cells a out),
      fun a => (perm a).trans (resume.retained.perm a)⟩
    exact fun hit => out.view v ((Field.key.dest_inside v).2 a hit)
  refine ⟨t,trace,path,done,steps,⟨resume.ok,
    resume.staging.keep v (fun a hit safe => effect.frame a hit (fun h => safe ((Field.key.dest_inside v).2 a h))),
    effect.resident v resume.ok resume.resident,retained,
    done.2.1,done.2.2,(congrArg State.sp kept).trans resume.sp,(effect.endpoint v).trans resume.result,
    ?_,?_,?_,?_,?_,resume.reads.trans (Reads.copy (u := c) entry done)⟩,?_,unchanged,effect⟩
  · exact (congrArg (fun z => z.readReg64 (.gpr 28)) kept).trans resume.work
  · exact (congrArg (fun z => z.readReg64 (.gpr 20)) kept).trans resume.request
  · exact (congrArg (fun z => z.readReg64 (.gpr 21)) kept).trans resume.lookup
  · exact (congrArg NodeFind.ARM64.keptMachine kept).trans resume.platform
  · exact (congrArg (fun z => z.readReg64 (.gpr 18)) kept).trans resume.fixed
  · exact (congrArg (fun z => z.readReg64 (.gpr 22)) kept).trans buffer

end Discv5.NodesRecord.ARM64
