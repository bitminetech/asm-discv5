import ImportedProofs.Discv5LookupAdvance.Output
import ImportedProofs.Discv5LookupAdvance.ARM64Queue
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : State}

variable {dest stop : Address} {q : Address}

theorem frame_room (o : Start l i peers d code initial) : 96 ≤ l.depth := by
  have own : 96 ≤ l.own := by
    unfold Layout.own
    rw [o.arch]
  unfold Layout.depth
  omega

theorem Handoff.done_stack (call : Handoff l code s u dest stop) (o : Start l i peers d code initial) :
    EmitDone.ARM64.stack u = native (childFrame l) ∧
      EmitDone.ARM64.actionStack u = native (stackAt l 96 96) ∧
      192 ≤ u.sp.toNat := by
  have frame : EmitDone.ARM64.stack u = native (childFrame l) := call.distance_stack o
  have height : (upper l).bytes = 96 := by unfold upper; rw [o.arch]
  refine ⟨frame,?_,?_⟩
  · change (⟨u.sp - 192#64,96⟩ : Region) = ⟨l.sp - 96#64,96⟩
    have top := child_top l
    rw [height] at top
    rw [(call.bounds o).1,show 192#64 = BitVec.ofNat 64 96 + 96#64 by rfl,← BitVec.sub_sub,top]
  · rw [(call.bounds o).1,o.envelope.level_nat,height]
    have := frame_room o
    have := o.space.valid.stackRoom
    omega

theorem Handoff.nested (call : Handoff l code s u dest stop) (o : Start l i peers d code initial)
    (hit : EmitDone.ARM64.LocalWrite u q) : NodesSend.nested l q := by
  obtain ⟨frame,lower,_⟩ := call.done_stack o
  rcases hit with top|below
  · rw [frame] at top
    exact child_nested o.space top
  · rw [lower] at below
    exact .inr ((o.space.stackAt_in (frame_room o) (n := 96) (by omega)).2 q below)

theorem QueueData.targetArea (f : QueueData l i u) :
    EmitDone.ARM64.input u = ⟨(lookupArea l i.lookup).base,32⟩ :=
  congrArg (fun z => (⟨z,32⟩ : Region)) f.target

theorem QueueData.fieldArea (f : QueueData l i u) :
    Action.ARM64.scratchLoan u = ⟨l.scratch.base+16,8⟩ :=
  congrArg (fun z => (⟨z,8⟩ : Region)) f.field

end Discv5.LookupAdvance.ARM64
