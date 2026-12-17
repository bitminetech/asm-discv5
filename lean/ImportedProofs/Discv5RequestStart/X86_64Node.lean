import ImportedProofs.Discv5RequestDispatch.Edit
import ImportedProofs.Discv5RequestDispatch.X86_64Transfer
import ImportedProofs.Discv5RequestStart.X86_64Transit
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem node_frame (base : Address) (g : Space l i code) (h : Holding l j s) :
    Reply.CallFrame l code (byteView s.mem) (byteView (nodeCall base s).mem) :=
  call_frame g h.arch s.mem _ (sitePC base 29) h.sp

theorem node_args (base : Address) (h : Holding l j s) (src : s.regs.rbx = q) :
    CopyArgs l (record l j.val).base q 104 (nodeCall base s) := by
  exact ⟨h.arch,h.sp,h.live,h.df,h.slot,src,rfl⟩

theorem node_entry (g : Space l i code) (h : Holding l j s) (d : Transfer l (record l j.val).base q 104) (src : s.regs.rbx = q)
    (host : CopyMapping auth (nodeCall base s) code) :
    Copy.X86_64.Entry (copyAuthority auth) (nodeCall base s) ∧
    CopyArgs l (record l j.val).base q 104 (nodeCall base s) :=
  let a := node_args base h src
  ⟨a.enter d g host,a⟩

theorem node_return {xs} (en : Copy.X86_64.Entry (copyAuthority auth) (nodeCall base s))
    (run : Copy.X86_64.Completed (nodeCall base s) t xs) :
    Resumed s t (sitePC base 29) := by
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority auth) (nodeCall base s) t xs en run
  have fx := congrArg fixedRegs abi.1
  refine ⟨abi.2.2.trans (Bucket.X86_64.read_write_word _ _ _),?_,?_,
    fx,(congrArg Cpu.ms abi.1).trans en.live⟩
  · rw [abi.2.1]; exact BitVec.sub_add_cancel s.regs.rsp 8#64
  · have rbx := congrArg (fun u : Cpu => u.regs.rbx) abi.1
    have rbp := congrArg (fun u : Cpu => u.regs.rbp) abi.1
    have r12 := congrArg (fun u : Cpu => u.regs.r12) abi.1
    have r13 := congrArg (fun u : Cpu => u.regs.r13) abi.1
    have r14 := congrArg (fun u : Cpu => u.regs.r14) abi.1
    have r15 := congrArg (fun u : Cpu => u.regs.r15) abi.1
    exact ⟨rbx,rbp,r12,r13,r14,r15⟩

end Discv5.RequestStart.X86_64
