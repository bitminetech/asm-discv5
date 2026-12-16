import ImportedProofs.Discv5OnTalkReq.X86_64Effect

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

structure Back (l : Layout) (initial : Cpu) (t : Cpu) : Prop where
  pc : t.rip = (sitePC initial.rip 9)
  sp : t.regs.rsp = (stack initial).base
  work : t.regs.r15 = l.scratch.base
  live : t.ms = none
  df : t.flags.df = false

theorem protected_regs {xs} (entry : ReqidOut.X86_64.Entry (access auth) s)
    (run : ReqidOut.X86_64.Completed s t xs) : fixedRegs t = fixedRegs s := by
  have eq := congrArg fixedRegs (ReqidOut.X86_64.execution_of_completed
    X86_64.discv5_rlp_bytes.equal entry run).stable
  exact eq

theorem first_fixed (initial : Cpu) :
    fixedRegs (first initial) = fixedRegs initial := by
  rfl

theorem Start.after_finish {xs} (o : Start l i id code initial) (entry : ReqidOut.X86_64.Entry (access auth) (first initial))
    (run : ReqidOut.X86_64.Completed (first initial) t xs) : Back l initial t ∧ fixedRegs t = fixedRegs initial := by
  have abi := links.finish.abi (access auth) (first initial) t xs entry run
  have regs := (protected_regs entry run).trans (first_fixed initial)
  refine ⟨?_,regs⟩
  have link : ReqidOut.X86_64.continuation (first initial) = sitePC initial.rip 9 :=
    Bucket.X86_64.read_write_word _ _ _
  have sp : t.regs.rsp = (stack initial).base := by
    rw [abi.2.1,o.args.sp,← o.sp,BitVec.sub_add_cancel]
  exact ⟨run.2.1.trans link,sp,abi.2.2.2.2.2.2.2.1.trans o.work,run.2.2,
    abi.2.2.2.2.2.2.2.2.trans o.direction⟩

end Discv5.OnTalkReq.X86_64
