import ImportedProofs.Discv5RequestDispatch.Buffer
import Proofs.Discv5RequestsResendARM64Deadline
import ImportedProofs.Discv5RequestDispatch.ARM64Sent

namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}

structure Holding (l : Layout) (j : Fin 32) (s : State) : Prop where
  arch : l.isa = .arm64
  sp : s.sp = l.sp
  work : s.readReg64 (.gpr 28) = l.scratch.base
  slot : s.readReg64 (.gpr 20) = (record l j.val).base
  live : s.status = .Running

theorem message_frame (base : Address) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code s.mem (messageCall base s).mem :=
  fun _ _ _ => rfl

theorem send_frame (base : Address) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code s.mem (sendCall base s).mem :=
  fun _ _ _ => rfl

theorem message_args (base : Address) (h : Holding l j s)
    (b : Buffer l i j w (messageCall base s).mem) :
    MessageArgs l j (messageCall base s) := by
  have work : RequestMessage.ARM64.scratch (messageCall base s) = l.scratch.base := h.work
  have slot : RequestMessage.ARM64.request (messageCall base s) = (record l j.val).base := h.slot
  have input := message_data b.core work slot (fun _ => b.fit)
  exact ⟨h.arch,h.sp,work,slot,h.live,input.1,input.2⟩

theorem send_args (base : Address) (h : Holding l j s) (origin : l.origin = .request j) :
    Reply.ARM64.Parameters l (childPC base .send) (sitePC base 38) (sendCall base s) := by
  have peer := record_target origin
  have ep := record_endpoint origin
  exact ⟨rfl,rfl,h.sp,h.work,h.slot.trans peer.symm,
    (congrArg (· + 72) h.slot).trans ep.symm,h.live⟩

end Discv5.RequestsResend.ARM64
