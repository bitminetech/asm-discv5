import ImportedProofs.Discv5LookupAdvance.Output
import ImportedProofs.Discv5LookupAdvance.X86_64Queue
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Cpu} {auth : EmitDone.X86_64.Grants}

variable {dest stop : Address} {q : Address}

theorem frame_room (o : Start l i peers d code initial) : 64 ≤ l.depth := by
  have own : 64 ≤ l.own := by
    unfold Layout.own
    rw [o.arch]
    change 64 ≤ 72
    decide
  unfold Layout.depth
  omega

theorem Handoff.done_stack (call : Handoff l code s u dest stop) (o : Start l i peers d code initial) :
    EmitDone.X86_64.stack u = native (childFrame l) ∧
      EmitDone.X86_64.actionStack u = native (stackAt l 64 64) ∧
      128 ≤ u.regs.rsp.toNat := by
  have frame : EmitDone.X86_64.stack u = native (childFrame l) := call.distance_stack o
  have height : (upper l).bytes = 64 := by unfold upper; rw [o.arch]
  refine ⟨frame,?_,?_⟩
  · change (⟨u.regs.rsp - 128#64,64⟩ : Region) = ⟨l.sp - 64#64,64⟩
    have top := child_top l
    rw [height] at top
    rw [(call.bounds o).1,show 128#64 = BitVec.ofNat 64 64 + 64#64 by rfl,← BitVec.sub_sub,top]
  · rw [(call.bounds o).1,o.envelope.level_nat,height]
    have := frame_room o
    have := o.space.valid.stackRoom
    omega

theorem Handoff.nested (call : Handoff l code s u dest stop) (o : Start l i peers d code initial)
    (hit : EmitDone.X86_64.LocalWrite u q) : NodesSend.nested l q := by
  obtain ⟨frame,lower,_⟩ := call.done_stack o
  rcases hit with top|below
  · rw [frame] at top
    exact child_nested o.space top
  · rw [lower] at below
    exact .inr ((o.space.stackAt_in (frame_room o) (n := 64) (by omega)).2 q below)

theorem QueueData.targetArea (f : QueueData l i u) :
    EmitDone.X86_64.input u = ⟨(lookupArea l i.lookup).base,32⟩ :=
  congrArg (fun z => (⟨z,32⟩ : Region)) f.target

theorem QueueData.fieldArea (f : QueueData l i u) :
    Action.X86_64.scratchLoan u = ⟨l.scratch.base+16,8⟩ :=
  congrArg (fun z => (⟨z,8⟩ : Region)) f.field

theorem Handoff.link_outside (call : Handoff l code s u dest stop) (o : Start l i peers d code initial)
    (hit : (EmitDone.X86_64.returnSlot u).Contains q) :
    ¬ EmitDone.X86_64.LocalWrite u q ∧ ¬ l.actions.Contains q := by
  change u.regs.rsp.toNat ≤ q.toNat ∧ q.toNat < u.regs.rsp.toNat + 8 at hit
  rw [call.sp] at hit
  have outer := (link_inside o.envelope o.space o.arch).2 q hit
  refine ⟨?_,(o.space.frame q outer).2.2⟩
  obtain ⟨body,lower,_⟩ := call.done_stack o
  rintro (top|nestedHit)
  · rw [body] at top
    exact Nat.not_lt_of_ge (o.envelope.level_nat ▸ hit.1 : l.sp.toNat + (upper l).bytes ≤ q.toNat) top.2
  · rw [lower] at nestedHit
    have low := o.space.stackAt_in (frame_room o) (n := 64) (by omega)
    exact o.space.apart q ⟨outer,low.2 q nestedHit⟩

end Discv5.LookupAdvance.X86_64
