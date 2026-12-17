import ImportedProofs.Discv5RequestsResend.ARM64Head
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}


variable {q : Address}

theorem remaining_step (j : Fin 32) :
    remaining j.val - 1#64 = remaining (j.val+1) := by
  unfold remaining
  have e : 32 - j.val = 32 - (j.val+1) + 1 := by omega
  rw [e,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem Searching.mark_pins (h : Searching l a code initial j.val q s) (v : BitVec 8) :
    Searching l a code initial j.val (sitePC initial.pc (markerTarget v))
      (marked initial.pc v s) :=
  ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame,h.peer,h.left⟩

theorem Searching.self_pins (h : Searching l a code initial j.val q s) (slot peer : Address) :
    Searching l a code initial j.val (sitePC initial.pc (selfTarget slot peer))
      (selfState initial.pc slot peer s) :=
  ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame,h.peer,h.left⟩

theorem Searching.nodeResult_pins (h : Searching l a code initial j.val q s) (v : Address) :
    Searching l a code initial j.val (sitePC initial.pc (nodeResultTarget v))
      (nodeResultState initial.pc v s) :=
  ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame,h.peer,h.left⟩

theorem Searching.endpointResult_pins (h : Searching l a code initial j.val q s) (v : Address) :
    Searching l a code initial j.val (sitePC initial.pc (endpointResultTarget v))
      (endpointResultState initial.pc v s) :=
  ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame,h.peer,h.left⟩

theorem Searching.advance_pins (h : Searching l a code initial j.val q s) :
    Searching l a code initial (j.val+1) (sitePC initial.pc (loopTarget (remaining j.val)))
      (advanced initial.pc (remaining j.val) s) :=
  ⟨rfl,h.sp,h.work,(congrArg (· + 152) h.slot).trans (record_succ l j.val).symm,h.fixed,h.live,h.frame,h.peer,remaining_step j⟩


end Discv5.RequestsResend.ARM64
