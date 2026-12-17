import ImportedProofs.Discv5NodesRecord.ARM64Disclosure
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


variable {e : Entry l s images} {f : Entry l t images} {w : State}


theorem FilterExit.staged (exit : FilterExit d s q r u t) (front : FrontLoad d s images) :
    StageBytes d s t.mem := by
  obtain ⟨next,_,_,path⟩ := exit
  obtain ⟨z,last,_,mem⟩ := next.leave front.valid front.header front.returnSite
  rw [fixed_steps path last rfl,mem]
  exact next.staging

theorem Terminal.staged {grant : WriteLoad d s} {history : LookupHistory} {events}
    (term : Terminal r grant u events t)
    (settled : Settled d s r q history u) (front : FrontLoad d s images)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r) :
    StageBytes d s t.mem := by
  obtain ⟨_,outcome,_⟩ := settled.result
  obtain ⟨path,_,entry,z,steps,b,done,_,_,tail,_,mem,_,frame,_⟩ :=
    settled.next.commit front.valid front.header front.returnSite grant.text init forward
      settled.frame outcome grant.route
  have other : Terminal r grant u steps b := ⟨path,entry,z,done,tail⟩
  rw [(term.unique other).1,mem]
  intro p hit
  have geometry := Layout.routing_valid front.valid (OnAddNode.valid_length settled.next.ok).2 grant.text
  have state : ¬l.stateRegion.Contains p :=
    fun against => front.valid.stateWorkspace p against ((Layout.record_inside front.valid).2 p hit)
  have st : ¬(l.routing d.wire (callerCode s)).nodeStack.Contains p := by
    unfold OnAddNode.Layout.nodeStack
    rw [Layout.routing_child]
    have safe := Layout.record_stack front.valid p hit
    exact fun k => safe ((Layout.stack_partition front.valid).2.2.1.2 p
      ((Layout.stack_partition front.valid).2.2.2.1.2 p k))
  have keep := frame p st
    (fun k => state ((OnAddNode.Layout.table_inside geometry).2 p k))
    (fun k => state ((OnAddNode.Layout.timer_inside geometry).2 p k))
  rw [Memory.read8,keep]
  exact settled.next.staging p hit

theorem FilterRun.staged {grant : WriteLoad d s} {g : AdmitLoad l s} {history : FilterHistory}
    (run : FilterRun r q g grant u history t) (front : FrontLoad d s images)
    (init : Initial l (reader s) q) : StageBytes d s t.mem := by
  cases run with
  | port _ exit _ | distance _ _ exit _ | localId _ _ _ exit _ => exact exit.staged front
  | accepted _ _ _ _ _ forward retired =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,choice,last⟩ := retired
    exact last.staged (choice.settled front.valid front.header init forward) front init forward

end Discv5.NodesRecord.ARM64
