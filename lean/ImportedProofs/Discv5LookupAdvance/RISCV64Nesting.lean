import ImportedProofs.Discv5LookupAdvance.Output
import ImportedProofs.Discv5LookupAdvance.RISCV64Queue
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Machine}

variable {dest stop : Address} {q : Address}

theorem frame_room (o : Start p base l i peers d code initial) : 112 ≤ l.depth := by
  have own : 112 ≤ l.own := by
    unfold Layout.own
    rw [o.arch]
  unfold Layout.depth
  omega

theorem Handoff.done_stack (call : Handoff p l code s u dest stop) (o : Start p base l i peers d code initial) :
    EmitDone.RISCV64.stack u = native (childFrame l) ∧
      EmitDone.RISCV64.nestedStack u = native (stackAt l 112 112) ∧
      224 ≤ (stackPointer u).toNat := by
  have frame : EmitDone.RISCV64.stack u = native (childFrame l) := call.distance_stack o
  have height : (upper l).bytes = 112 := by unfold upper; rw [o.arch]
  refine ⟨frame,?_,?_⟩
  · rw [EmitDone.RISCV64.nestedStack,frame]; rfl
  · rw [(call.bounds o).1,o.envelope.level_nat,height]
    have := frame_room o
    have := o.space.valid.stackRoom
    omega

theorem Handoff.nested (call : Handoff p l code s u dest stop) (o : Start p base l i peers d code initial)
    (hit : EmitDone.RISCV64.PrivateStack u q) : NodesSend.nested l q := by
  obtain ⟨frame,lower,_⟩ := call.done_stack o
  rcases hit with top|below
  · rw [frame] at top
    exact child_nested o.space top
  · rw [lower] at below
    exact .inr ((o.space.stackAt_in (frame_room o) (n := 112) (by omega)).2 q below)

theorem QueueData.targetArea (f : QueueData p l i u) :
    EmitDone.RISCV64.targetRegion u = ⟨(lookupArea l i.lookup).base,32⟩ :=
  congrArg (fun z => (⟨z,32⟩ : Region)) f.target

theorem QueueData.fieldArea (f : QueueData p l i u) :
    Action.RISCV64.scratchLoan u = ⟨l.scratch.base+16,8⟩ :=
  congrArg (fun z => (⟨z,8⟩ : Region)) f.field

end Discv5.LookupAdvance.RISCV64
