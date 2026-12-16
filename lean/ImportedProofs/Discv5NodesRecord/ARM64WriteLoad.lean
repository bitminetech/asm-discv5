import ImportedProofs.Discv5NodesRecord.ARM64Screen
import ImportedProofs.Discv5NodesRecord.ARM64StagePair
import ImportedProofs.Discv5NodesRecord.ARM64Finish
import ImportedProofs.Discv5NodesRecord.ARM64Commit
import ImportedProofs.Discv5NodesRecord.ARM64Increment

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

/-- The optional lookup needs a queue loan and a writable counter only
    when the caller supplied a lookup slot. -/
structure LookupLoad (l : Layout) (s : State) where
  ready : QueueReady l (reader s)
  find : FindLoad l s
  emit : EmitLoad l s
  counter : s.mem.canRead l.found.base 8 = true
  update : s.mem.canWrite l.found.base 8 = true
  insert : InsertLoad l s

structure WriteLoad {l : Layout} (d : Descriptor l) (s : State) where
  text : l.ProtectedText (callerCode s)
  stage : StageLoad l s
  route : RoutingLoad l d.wire (callerCode s) s
  lookup : ∀ idx, l.lookupIndex = some idx → LookupLoad l s

theorem Checkpoint.prepare (resume : Checkpoint d s u r 80)
    (e : FrontLoad d s images) (w : WriteLoad d s)
    (before : Unchanged l (reader u) (reader s)) :
    let a := sendIdentifier l s.pc u
    Copy.ARM64.Entry a ∧
    ∃ mid first, Replay s.pc (continuation s) u (identifierTrace s.pc) a ∧
      Copy.ARM64.Completed a mid first ∧ first.length = Target.arm64.copySteps 32 ∧
      let b := sendKey l s.pc mid
      Copy.ARM64.Entry b ∧
      ∃ t second, Replay s.pc (continuation s) mid (keyTrace s.pc) b ∧
        Copy.ARM64.Completed b t second ∧ second.length = Target.arm64.copySteps 33 ∧
        Buffered d s t r 92 ∧ Unchanged l (reader t) (reader s) := by
  obtain ⟨aReady,mid,first,path,copied,len,bReady,t,second,tail,done,count,next,same⟩ :=
    resume.stage_pair e.valid e.header e.returnSite w.stage
  exact ⟨aReady,mid,first,path,copied,len,bReady,t,second,tail,done,count,next,same.trans before⟩

end Discv5.NodesRecord.ARM64
