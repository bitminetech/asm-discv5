import ImportedProofs.Discv5LookupStart.X86_64Queue
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Cpu} {dest stop : Address}

theorem Handoff.done_stack (call : Handoff l code s u dest stop) (o : Start l i book d code initial)
    (hit : EmitDone.X86_64.LocalWrite u q) : Below l q ∧ q.toNat < u.regs.rsp.toNat := by
  obtain ⟨low,_,high⟩ := call.bounds o
  rcases hit with hit|hit
  ·
    change (u.regs.rsp-64#64).toNat ≤ q.toNat ∧ q.toNat < (u.regs.rsp-64#64).toNat + 64 at hit
    rw [BitVec.toNat_sub_of_le (by change 64 ≤ u.regs.rsp.toNat; omega),show (64#64).toNat = 64 by rfl] at hit
    unfold Below
    omega
  ·
    change (u.regs.rsp-128#64).toNat ≤ q.toNat ∧ q.toNat < (u.regs.rsp-128#64).toNat + 64 at hit
    rw [BitVec.toNat_sub_of_le (by change 128 ≤ u.regs.rsp.toNat; omega),show (128#64).toNat = 128 by rfl] at hit
    unfold Below
    omega

theorem Handoff.nested (call : Handoff l code s u dest stop) (o : Start l i book d code initial)
    (hit : EmitDone.X86_64.LocalWrite u q) : Below l q := (call.done_stack o hit).1

theorem QueueData.targetArea (f : QueueData l i initial u) :
    EmitDone.X86_64.input u = ⟨(source initial),32⟩ :=
  congrArg (fun z => (⟨z,32⟩ : Region)) f.target

theorem QueueData.fieldArea (f : QueueData l i initial u) :
    Action.X86_64.scratchLoan u = ⟨l.scratch.base+16,8⟩ :=
  congrArg (fun z => (⟨z,8⟩ : Region)) f.field

theorem Handoff.link_outside (call : Handoff l code s u dest stop) (o : Start l i book d code initial)
    (hit : (EmitDone.X86_64.returnSlot u).Contains q) :
    ¬ EmitDone.X86_64.LocalWrite u q ∧ ¬ l.actions.Contains q := by
  have outer := (call.link o).2 q hit
  exact ⟨fun b => Nat.not_lt_of_ge hit.1 (call.done_stack o b).2,
    fun b => (LookupAdvance.data_region o.space (.inr (.inr b))).2.1 outer⟩

end Discv5.LookupStart.X86_64
