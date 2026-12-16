import Equal.Discv5CopyARM64
import ImportedProofs.Discv5NodesRecord.ARM64Buffered

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Target)

theorem Checkpoint.stage_pair (resume : Checkpoint d s u r 80) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (load : StageLoad l s) :
    let a := sendIdentifier l s.pc u
    Copy.ARM64.Entry a ∧
    ∃ mid first, Replay s.pc (continuation s) u (identifierTrace s.pc) a ∧
      Copy.ARM64.Completed a mid first ∧ first.length = Target.arm64.copySteps 32 ∧
      let b := sendKey l s.pc mid
      Copy.ARM64.Entry b ∧
      ∃ t second, Replay s.pc (continuation s) mid (keyTrace s.pc) b ∧
        Copy.ARM64.Completed b t second ∧ second.length = Target.arm64.copySteps 33 ∧
        Buffered d s t r 92 ∧ Unchanged l (reader t) (reader u) := by
  have first := Checkpoint.stage_identifier ARM64.discv5_copy.equal resume v h loan load
  generalize sendIdentifier l s.pc u = child at first ⊢
  obtain ⟨entry,mid,tr,path,done,steps,next,buffer,stable,effect⟩ := first
  refine ⟨entry,mid,tr,path,done,steps,?_⟩
  have second := Checkpoint.stage_key ARM64.discv5_copy.equal next v h loan buffer load
  generalize sendKey l s.pc mid = key at second ⊢
  obtain ⟨entry',t,tr',path',done',steps',finish,buffer',stable',effect'⟩ := second
  exact ⟨entry',t,tr',path',done',steps',Buffered.of_copies v resume finish buffer' effect effect',
    stable'.trans stable⟩

end Discv5.NodesRecord.ARM64
