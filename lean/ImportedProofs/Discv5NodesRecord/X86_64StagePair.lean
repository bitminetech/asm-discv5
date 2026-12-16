import Equal.Discv5CopyX86_64
import ImportedProofs.Discv5NodesRecord.X86_64Buffered

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Target)

theorem Checkpoint.stage_pair (resume : Checkpoint d s u r 69) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {g : Copy.X86_64.Grants} (valid : canonical (childPC s.rip .copy) = true)
    (load : StageLoad l g s) :
    let a := sendIdentifier l s.rip u
    Copy.X86_64.Entry g a ∧
    ∃ mid first, Replay s.rip (continuation s) u (identifierTrace l s.rip) a ∧
      Copy.X86_64.Completed a mid first ∧ first.length = Target.x86_64.copySteps 32 ∧
      let b := sendKey l s.rip mid
      Copy.X86_64.Entry g b ∧
      ∃ t second, Replay s.rip (continuation s) mid (keyTrace l s.rip) b ∧
        Copy.X86_64.Completed b t second ∧ second.length = Target.x86_64.copySteps 33 ∧
        Buffered d s t r 78 ∧ Unchanged l (reader t) (reader u) := by
  have first := Checkpoint.stage_identifier X86_64.discv5_copy.equal resume v h loan valid load
  generalize sendIdentifier l s.rip u = child at first ⊢
  obtain ⟨entry,mid,tr,path,done,steps,next,buffer,stable,effect⟩ := first
  refine ⟨entry,mid,tr,path,done,steps,?_⟩
  have second := Checkpoint.stage_key X86_64.discv5_copy.equal next v h loan buffer valid load
  generalize sendKey l s.rip mid = key at second ⊢
  obtain ⟨entry',t,tr',path',done',steps',finish,buffer',stable',effect'⟩ := second
  exact ⟨entry',t,tr',path',done',steps',Buffered.of_copies v resume finish buffer' effect effect',
    stable'.trans stable⟩

end Discv5.NodesRecord.X86_64
