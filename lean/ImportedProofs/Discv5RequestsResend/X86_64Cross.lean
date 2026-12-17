import ImportedProofs.Discv5RequestsResend.X86_64Holding
namespace Discv5.RequestsResend.X86_64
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

structure Resumed (s t : Cpu) (pc : Address) : Prop where
  pc : t.rip = pc
  sp : t.regs.rsp = s.regs.rsp
  saved : Discv5.NodeAdd.X86_64.Nonvolatile s t
  fixed : fixedRegs t = fixedRegs s
  live : t.ms = none

theorem Resumed.holds {pc : Address} (back : Resumed s t pc) (h : Holding l j s) : Holding l j t := by
  have df : t.flags.df = s.flags.df := congrArg (fun v => v.2.2.2.2.2) back.fixed
  exact ⟨h.arch,(congrArg (· - 8#64) back.sp).trans h.sp,back.saved.2.2.2.2.2.trans h.work,
    back.saved.2.1.trans h.slot,back.live,df.trans h.df⟩

theorem message_return {xs} (en : RequestMessage.X86_64.Entry auth (messageCall base s))
    (run : RequestMessage.X86_64.completed (messageCall base s) t xs) :
    Resumed s t (sitePC base 31) := by
  have abi := X86_64.discv5_request_message.equal.abi auth (messageCall base s) t xs en run
  refine ⟨run.2.1.trans (Bucket.X86_64.read_write_word _ _ _),?_,abi.2.2,fixed_message (s := messageCall base s) en run,run.2.2⟩
  rw [abi.1]
  exact BitVec.sub_add_cancel s.regs.rsp 8#64

theorem send_return (out : SendMessage.X86_64.Returned l (sendCall base s) t) :
    Resumed s t (sitePC base 35) := by
  refine ⟨out.pc.trans (Bucket.X86_64.read_write_word _ _ _),?_,out.saved,out.fixed,out.running⟩
  rw [out.sp]
  exact BitVec.sub_add_cancel s.regs.rsp 8#64

end Discv5.RequestsResend.X86_64
