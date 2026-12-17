import ImportedProofs.Discv5OnFindNode.X86_64Item
import ImportedProofs.Discv5OnFindNode.X86_64Distance
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {auth : MsgFinish.X86_64.Authority}

theorem field_abi {d : Query} {xs} (checked : Equal Discv5.Requirements.MsgField.X86_64.requirements)
    (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) s (shape d)) (run : Discv5.Requirements.MsgField.X86_64.Completed s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,h,sp⟩ := checked.abi (fieldAuthority auth) s (shape d) t xs entry run
  have same := h
  unfold Discv5.Model.MsgField.X86_64.Preserves at same
  have live := (congrArg Cpu.ms same).trans entry.live
  have ff := congrArg fixedRegs same
  have mm := congrArg Cpu.mem same
  have rbx := congrArg (fun u : Cpu => u.regs.rbx) same
  have rbp := congrArg (fun u : Cpu => u.regs.rbp) same
  have r12 := congrArg (fun u : Cpu => u.regs.r12) same
  have r13 := congrArg (fun u : Cpu => u.regs.r13) same
  have r14 := congrArg (fun u : Cpu => u.regs.r14) same
  have r15 := congrArg (fun u : Cpu => u.regs.r15) same
  exact ⟨⟨pc,sp,live,⟨rbx,rbp,r12,r13,r14,r15⟩,ff⟩,mm⟩

theorem item_abi {xs} (checked : Equal ItemUInt.X86_64.requirements)
    (entry : ItemUInt.X86_64.Entry (itemAuthority auth) s)
    (run : ItemUInt.X86_64.Completed s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,sp,live,h⟩ := checked.abi (itemAuthority auth) s t xs entry run
  have same := h.symm
  have ff := congrArg fixedRegs same
  have mm := congrArg Cpu.mem same
  have rbx := congrArg (fun u : Cpu => u.regs.rbx) same
  have rbp := congrArg (fun u : Cpu => u.regs.rbp) same
  have r12 := congrArg (fun u : Cpu => u.regs.r12) same
  have r13 := congrArg (fun u : Cpu => u.regs.r13) same
  have r14 := congrArg (fun u : Cpu => u.regs.r14) same
  have r15 := congrArg (fun u : Cpu => u.regs.r15) same
  exact ⟨⟨pc,sp,live,⟨rbx,rbp,r12,r13,r14,r15⟩,ff⟩,mm⟩

theorem distance_abi {xs} (checked : Equal LogDistance.X86_64.requirements)
    (entry : LogDistance.X86_64.Entry (logAuthority auth) s) (run : LogDistance.X86_64.Completed s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,sp,live,h⟩ := checked.abi (logAuthority auth) s t xs entry run
  have same := h.symm
  have ff := congrArg fixedRegs same
  have mm := congrArg Cpu.mem same
  have rbx := congrArg (fun u : Cpu => u.regs.rbx) same
  have rbp := congrArg (fun u : Cpu => u.regs.rbp) same
  have r12 := congrArg (fun u : Cpu => u.regs.r12) same
  have r13 := congrArg (fun u : Cpu => u.regs.r13) same
  have r14 := congrArg (fun u : Cpu => u.regs.r14) same
  have r15 := congrArg (fun u : Cpu => u.regs.r15) same
  exact ⟨⟨pc,sp,live,⟨rbx,rbp,r12,r13,r14,r15⟩,ff⟩,mm⟩

end Discv5.OnFindNode.X86_64
