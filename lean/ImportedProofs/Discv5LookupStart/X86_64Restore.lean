import ImportedProofs.Discv5LookupStart.X86_64DonePost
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

variable {u : Cpu}

theorem zero_return {xs} (en : Zero.X86_64.Entry (RequestStart.X86_64.zeroAuthority auth) u)
    (run : Zero.X86_64.Completed u t xs) : Returned u t := by
  have abi := X86_64.discv5_zero.equal.abi (RequestStart.X86_64.zeroAuthority auth) u t xs en run
  have fx := congrArg fixedRegs abi.1
  refine ⟨abi.2.2,abi.2.1,(congrArg Cpu.ms abi.1).trans en.live,?_,fx⟩
  have rbx := congrArg (fun u : Cpu => u.regs.rbx) abi.1
  have rbp := congrArg (fun u : Cpu => u.regs.rbp) abi.1
  have r12 := congrArg (fun u : Cpu => u.regs.r12) abi.1
  have r13 := congrArg (fun u : Cpu => u.regs.r13) abi.1
  have r14 := congrArg (fun u : Cpu => u.regs.r14) abi.1
  have r15 := congrArg (fun u : Cpu => u.regs.r15) abi.1
  exact ⟨rbx,rbp,r12,r13,r14,r15⟩

theorem copy_return {xs} (en : Copy.X86_64.Entry (copyAuthority auth) u)
    (run : Copy.X86_64.Completed u t xs) : Returned u t := by
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority auth) u t xs en run
  have fx := congrArg fixedRegs abi.1
  refine ⟨abi.2.2,abi.2.1,(congrArg Cpu.ms abi.1).trans en.live,?_,fx⟩
  have rbx := congrArg (fun u : Cpu => u.regs.rbx) abi.1
  have rbp := congrArg (fun u : Cpu => u.regs.rbp) abi.1
  have r12 := congrArg (fun u : Cpu => u.regs.r12) abi.1
  have r13 := congrArg (fun u : Cpu => u.regs.r13) abi.1
  have r14 := congrArg (fun u : Cpu => u.regs.r14) abi.1
  have r15 := congrArg (fun u : Cpu => u.regs.r15) abi.1
  exact ⟨rbx,rbp,r12,r13,r14,r15⟩

end Discv5.LookupStart.X86_64
