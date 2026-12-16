import ImportedProofs.Discv5NodesRecord.X86_64Screen
import ImportedProofs.Discv5NodesRecord.X86_64StagePair
import ImportedProofs.Discv5NodesRecord.X86_64Finish
import ImportedProofs.Discv5NodesRecord.X86_64Commit
import ImportedProofs.Discv5NodesRecord.X86_64Increment

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

/-- The optional lookup needs a queue loan and a writable counter only
    when the caller supplied a lookup slot. -/
structure LookupLoad (l : Layout) (s : Cpu) where
  ready : QueueReady l (reader s)
  findPC : canonical (childPC s.rip .find) = true
  emitPC : canonical (childPC s.rip .emit) = true
  insertPC : canonical (childPC s.rip .insert) = true
  findGrant : CandidateFind.X86_64.Authority
  find : FindLoad l findGrant s
  emitGrant : EmitFound.X86_64.Grants
  emit : EmitLoad l emitGrant s
  insertGrant : CandidateFind.X86_64.Authority
  insert : InsertLoad l insertGrant s

structure WriteLoad {l : Layout} (d : Descriptor l) (s : Cpu) where
  text : l.ProtectedText (callerCode s)
  stageGrant : Copy.X86_64.Grants
  stage : StageLoad l stageGrant s
  routePC : canonical (sitePC s.rip 92) = true
  nodeGrant : NodeAdd.X86_64.Grants
  route : RoutingLoad l d.wire (callerCode s) nodeGrant s
  lookup : ∀ idx, l.lookupIndex = some idx → LookupLoad l s

theorem Checkpoint.prepare (resume : Checkpoint d s u r 69)
    (e : FrontLoad d s mode) (w : WriteLoad d s)
    (before : Unchanged l (reader u) (reader s)) :
    let a := sendIdentifier l s.rip u
    Copy.X86_64.Entry w.stageGrant a ∧
    ∃ mid first, Replay s.rip (continuation s) u (identifierTrace l s.rip) a ∧
      Copy.X86_64.Completed a mid first ∧ first.length = Target.x86_64.copySteps 32 ∧
      let b := sendKey l s.rip mid
      Copy.X86_64.Entry w.stageGrant b ∧
      ∃ t second, Replay s.rip (continuation s) mid (keyTrace l s.rip) b ∧
        Copy.X86_64.Completed b t second ∧ second.length = Target.x86_64.copySteps 33 ∧
        Buffered d s t r 78 ∧ Unchanged l (reader t) (reader s) := by
  obtain ⟨aReady,mid,first,path,copied,len,bReady,t,second,tail,done,count,next,same⟩ :=
    resume.stage_pair e.valid e.header e.returnSite e.copyValid w.stage
  exact ⟨aReady,mid,first,path,copied,len,bReady,t,second,tail,done,count,next,same.trans before⟩

end Discv5.NodesRecord.X86_64
