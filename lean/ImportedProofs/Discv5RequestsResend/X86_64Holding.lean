import ImportedProofs.Discv5RequestDispatch.X86_64Buffer
import Proofs.Discv5RequestsResendX86_64Deadline
import ImportedProofs.Discv5RequestDispatch.X86_64Sent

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

structure Holding (l : Layout) (j : Fin 32) (s : Cpu) : Prop where
  arch : l.isa = .x86_64
  sp : s.regs.rsp-8#64 = l.sp
  work : s.regs.r15 = l.scratch.base
  slot : s.regs.rbp = (record l j.val).base
  live : s.ms = none
  df : s.flags.df = false

theorem message_frame (base : Address) (g : Space l i code) (h : Holding l j s) :
    Reply.CallFrame l code (byteView s.mem) (byteView (messageCall base s).mem) :=
  call_frame g h.arch s.mem _ (sitePC base 31) h.sp

theorem send_frame (base : Address) (g : Space l i code) (h : Holding l j s) :
    Reply.CallFrame l code (byteView s.mem) (byteView (sendCall base s).mem) :=
  call_frame g h.arch s.mem _ (sitePC base 35) h.sp

theorem message_args (base : Address) (h : Holding l j s)
    (b : Buffer l i j w (byteView (messageCall base s).mem)) :
    MessageArgs l j (messageCall base s) := by
  have work : RequestMessage.X86_64.scratch (messageCall base s) = l.scratch.base := h.work
  have slot : RequestMessage.X86_64.request (messageCall base s) = (record l j.val).base := h.slot
  have input := message_data b.core work slot (fun _ => b.fit)
  exact ⟨h.arch,h.sp,work,slot,h.live,h.df,input.1,input.2⟩

theorem send_args (base : Address) (h : Holding l j s) (origin : l.origin = .request j) :
    Reply.X86_64.Parameters l (childPC base .send) (sitePC base 35) (sendCall base s) := by
  have peer := record_target origin
  have ep := record_endpoint origin
  exact ⟨rfl,Bucket.X86_64.read_write_word _ _ _,h.sp,h.work,h.slot.trans peer.symm,
    (congrArg (· + 72) h.slot).trans ep.symm,h.live,h.df⟩

end Discv5.RequestsResend.X86_64
