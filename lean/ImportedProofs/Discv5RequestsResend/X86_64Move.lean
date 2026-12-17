import ImportedProofs.Discv5RequestsResend.X86_64Head
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}


variable {q : Address}

theorem remaining_step (j : Fin 32) :
    remaining j.val - 1#64 = remaining (j.val+1) := by
  unfold remaining
  have e : 32 - j.val = 32 - (j.val+1) + 1 := by omega
  rw [e,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem Searching.mark_pins (h : Searching l a code initial j.val q s) (v : BitVec 8) :
    Searching l a code initial j.val (sitePC initial.rip (markerTarget v))
      (marked initial.rip v s) :=
  ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame,h.peer,h.left⟩

theorem Searching.self_pins (h : Searching l a code initial j.val q s) (slot peer : Address) :
    Searching l a code initial j.val (sitePC initial.rip (selfTarget slot peer))
      (selfState initial.rip slot peer s) :=
  ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame,h.peer,h.left⟩

theorem Searching.nodeResult_pins (h : Searching l a code initial j.val q s) (v : Address) :
    Searching l a code initial j.val (sitePC initial.rip (nodeResultTarget v))
      (nodeResultState initial.rip v s) :=
  ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame,h.peer,h.left⟩

theorem Searching.endpointResult_pins (h : Searching l a code initial j.val q s) (v : Address) :
    Searching l a code initial j.val (sitePC initial.rip (endpointResultTarget v))
      (endpointResultState initial.rip v s) :=
  ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame,h.peer,h.left⟩

theorem Searching.advance_pins (h : Searching l a code initial j.val q s) :
    Searching l a code initial (j.val+1) (sitePC initial.rip (loopTarget (remaining j.val)))
      (advanced initial.rip (remaining j.val) s) :=
  ⟨rfl,h.sp,h.work,(congrArg (· + 152) h.slot).trans (record_succ l j.val).symm,h.fixed,h.live,h.frame,h.peer,(congrArg (· - 1#64) h.left).trans (remaining_step j)⟩


end Discv5.RequestsResend.X86_64
