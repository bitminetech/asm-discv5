import ImportedProofs.Discv5RequestEnd.X86_64RemoveApply
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem remove_return {u : Cpu} {authr : Requirements.NodeRemove.X86_64.Authority} {ys} (entry : Requirements.NodeRemove.X86_64.Entry authr u)
    (run : Requirements.NodeRemove.X86_64.Completed u t ys) : Returned u t := by
  obtain ⟨pc,keep,sp⟩ := X86_64.discv5_node_remove.equal.abi authr u t ys entry run
  refine ⟨pc,sp,(congrArg Cpu.ms keep).trans entry.call.start.live,?_,by have h := congrArg fixedRegs keep; exact h⟩
  exact ⟨by have h := congrArg (fun c : Cpu => c.regs.rbx) keep; exact h,
    by have h := congrArg (fun c : Cpu => c.regs.rbp) keep; exact h,
    by have h := congrArg (fun c : Cpu => c.regs.r12) keep; exact h,
    by have h := congrArg (fun c : Cpu => c.regs.r13) keep; exact h,
    by have h := congrArg (fun c : Cpu => c.regs.r14) keep; exact h,
    by have h := congrArg (fun c : Cpu => c.regs.r15) keep; exact h⟩

end Discv5.RequestEnd.X86_64
